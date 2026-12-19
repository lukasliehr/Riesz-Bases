module

public import RieszBases.Toolkit.PaleyWiener
public import RieszBases.Transfer

@[expose] public section

/-!
# Normalization of a Riesz basis to integer frequencies

If a compact set `K` admits a Riesz basis of exponentials, then for every `ρ > 0` some homothetic
copy `r • K` with `r > 0` lies in the cube `(-ρ, ρ)^d` and admits a Riesz basis of exponentials
with frequencies in `ℤ^d`. The proof moves every frequency to the nearest point of `q⁻¹ ℤ^d`
(Paley–Wiener stability) and then rescales.
-/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Real

namespace RieszBases

local notation "E^" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The scaling `x ↦ c • x` as a continuous linear equivalence. -/
noncomputable def scaleCLE (c : ℝ) (hc : c ≠ 0) : (E^d) ≃L[ℝ] (E^d) :=
  (LinearEquiv.smulOfNeZero ℝ (E^d) c hc).toContinuousLinearEquiv

theorem scaleCLE_apply (c : ℝ) (hc : c ≠ 0) (x : E^d) : scaleCLE c hc x = c • x := rfl

theorem adjoint_scaleCLE (c : ℝ) (hc : c ≠ 0) :
    ContinuousLinearMap.adjoint ((scaleCLE c hc : (E^d) ≃L[ℝ] (E^d)) : (E^d) →L[ℝ] (E^d)) =
      ((scaleCLE c hc : (E^d) ≃L[ℝ] (E^d)) : (E^d) →L[ℝ] (E^d)) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  simp only [ContinuousLinearEquiv.coe_coe, scaleCLE_apply, real_inner_smul_left,
    real_inner_smul_right]

theorem abs_coord_le_norm (x : E^d) (j : Fin d) : |x j| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x j
  simpa [Real.norm_eq_abs] using this

/-- Re-indexing a Riesz basis of exponentials along an injective change of frequencies. -/
theorem isRieszBasisOfExponentials_image_of_isRieszFamily {K Λ : Set (E^d)} (ζ : (E^d) → E^d)
    (hinj : InjOn ζ Λ)
    (h : IsRieszFamily (volume.restrict K) (fun ξ : Λ => e (ζ ξ))) :
    IsRieszBasisOfExponentials K (ζ '' Λ) := by
  rw [isRieszBasisOfExponentials_iff]
  set σ : Λ ≃ ζ '' Λ := Equiv.Set.imageOfInjOn ζ Λ hinj
  have h2 := h.comp_equiv σ.symm
  refine h2.congr ?_
  funext η
  congr 1
  exact congrArg Subtype.val (σ.apply_symm_apply η)

theorem exists_lattice_normalization {K : Set (E^d)} (hKc : IsCompact K)
    (h : AdmitsRieszBasisOfExponentials K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (r : ℝ) (Λ : Set (E^d)), 0 < r ∧ (∀ ξ ∈ Λ, ∀ j, ∃ n : ℤ, ξ j = n) ∧
      (∀ x ∈ K, ∀ j, |(r • x) j| < ρ) ∧
      IsRieszBasisOfExponentials ((fun x => r • x) '' K) Λ := by
  obtain ⟨Λ₀, hΛ₀⟩ := h
  have hRB := (isRieszBasisOfExponentials_iff K Λ₀).1 hΛ₀
  obtain ⟨α, β, hα, hαβ, hb⟩ := hRB.bounds
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  set a := max R 0 + 1 with ha_def
  have ha : 0 < a := by positivity
  have hKa : ∀ x ∈ K, ∀ j, |x j| ≤ a := fun x hx j =>
    (abs_coord_le_norm x j).trans ((hR x hx).trans ((le_max_left _ _).trans (by linarith)))
  set μ := volume.restrict K with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
  have hbox : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ a :=
    ae_restrict_of_forall_mem hKc.measurableSet fun x hx => hKa x hx
  -- choose the lattice `q⁻¹ ℤ^d`
  have hlim : Tendsto (fun q : ℕ => (Real.exp (2 * π * a * (1 / (2 * (q : ℝ)))) ^ d - 1) *
      Real.sqrt β) atTop (𝓝 ((Real.exp (2 * π * a * 0) ^ d - 1) * Real.sqrt β)) := by
    have h1 : Tendsto (fun q : ℕ => 1 / (2 * (q : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ) < 2)
      exact (this.inv_tendsto_atTop).congr fun q => by simp only [Pi.inv_apply, one_div]
    refine Tendsto.mul_const _ (Tendsto.sub_const ?_ _)
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0).comp h1
      |>.pow d
  simp only [mul_zero, Real.exp_zero, one_pow, sub_self, zero_mul] at hlim
  obtain ⟨q, hq⟩ := ((hlim.eventually (gt_mem_nhds (Real.sqrt_pos.2 hα))).and
    (eventually_ge_atTop 1)).exists
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.2
  have hqpos : (0 : ℝ) < q := by linarith
  set ε := 1 / (2 * (q : ℝ)) with hε_def
  have hε : 0 ≤ ε := by positivity
  -- round every frequency
  set ζ : (E^d) → E^d := fun ξ => WithLp.toLp 2 (fun j => (round ((q : ℝ) * ξ j) : ℝ) / q)
    with hζdef
  have hζ : ∀ ξ : E^d, ∀ j, |ζ ξ j - ξ j| ≤ ε := by
    intro ξ j
    have h1 : ζ ξ j - ξ j = (round ((q : ℝ) * ξ j) - (q : ℝ) * ξ j) / q := by
      simp only [hζdef, PiLp.toLp_apply]; field_simp
    rw [h1, abs_div, abs_of_pos hqpos, hε_def, abs_sub_comm]
    rw [div_le_div_iff₀ hqpos (by positivity)]
    have := abs_sub_round ((q : ℝ) * ξ j)
    nlinarith
  obtain ⟨hRB', hinj'⟩ := isRieszFamily_perturb ha.le hε hbox hRB hα hαβ hb hq.1
    (fun ξ : Λ₀ => ζ ξ) fun ξ j => hζ ξ j
  have hinj : InjOn ζ Λ₀ := fun x hx y hy hxy => by
    have := @hinj' ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact congrArg Subtype.val this
  have h₁ : IsRieszBasisOfExponentials K (ζ '' Λ₀) :=
    isRieszBasisOfExponentials_image_of_isRieszFamily ζ hinj hRB'
  -- rescale by `c = q m` with `a / c < ρ`
  obtain ⟨m, hm⟩ := exists_nat_gt (a / (ρ * q))
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  set c : ℝ := q * m with hc_def
  have hc0 : 0 < c := by positivity
  have hac : a / c < ρ := by
    rw [div_lt_iff₀ hc0]
    rw [div_lt_iff₀ (by positivity)] at hm
    nlinarith
  have h₂ := isRieszBasisOfExponentials_preimage_affine (scaleCLE c hc0.ne') 0 h₁
  rw [adjoint_scaleCLE] at h₂
  refine ⟨c⁻¹, ((scaleCLE c hc0.ne' : (E^d) ≃L[ℝ] (E^d)) : (E^d) →L[ℝ] (E^d)) '' (ζ '' Λ₀),
    inv_pos.2 hc0, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨ξ, -, rfl⟩, rfl⟩ j
    refine ⟨m * round ((q : ℝ) * ξ j), ?_⟩
    simp only [ContinuousLinearEquiv.coe_coe, scaleCLE_apply, PiLp.smul_apply, hζdef,
      PiLp.toLp_apply, smul_eq_mul, hc_def]
    push_cast
    field_simp
  · intro x hx j
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc0]
    calc c⁻¹ * |x j| ≤ c⁻¹ * a := mul_le_mul_of_nonneg_left (hKa x hx j) (by positivity)
      _ = a / c := by ring
      _ < ρ := hac
  · convert h₂ using 1
    ext y
    simp only [mem_image, mem_preimage, ContinuousLinearEquiv.coe_coe, scaleCLE_apply, add_zero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
    · intro hy
      exact ⟨c • y, hy, by rw [smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]⟩

end RieszBases
