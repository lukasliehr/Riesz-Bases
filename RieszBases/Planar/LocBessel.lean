module

public import RieszBases.Planar.FunHilbert
public import RieszBases.Box
public import RieszBases.Toolkit.Normalization

@[expose] public section

/-!
# Locally Bessel families and good sets

* `LocBessel ξ`: the exponentials `e (ξ i)` have an upper Riesz bound on every bounded measurable
  set;
* `Good K`: some family `ξ` (indexed by a type in `Type`) gives a Riesz basis of `L²(K)`
  (`IsRieszFamily`) and is locally Bessel;
* `Good.admits`: a good set admits a Riesz basis of exponentials;
* `good_of_volume_eq_zero`, `Good.preimage_affine`, `Good.image_affine`;
* `locBessel_intVec`, `LocBessel.perturb`, `LocBessel.sum`, `LocBessel.adjoint`.
-/

open MeasureTheory Set Finset Filter
open scoped ComplexConjugate ENNReal Real

namespace RieszBases

local notation "E^" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {ι : Type*}

/-- `ξ` is **locally Bessel**: on every bounded measurable set the exponentials `e (ξ i)` have an
upper Riesz bound. -/
def LocBessel (ξ : ι → E^d) : Prop :=
  ∀ K : Set (E^d), MeasurableSet K → Bornology.IsBounded K → ∃ β : ℝ, 0 ≤ β ∧
    ∀ (S : Finset ι) (c : ι → ℂ),
      ∫ x in K, ‖∑ i ∈ S, c i * e (ξ i) x‖ ^ 2 ≤ β * ∑ i ∈ S, ‖c i‖ ^ 2

/-- `K` is **good**: some locally Bessel family of exponentials is a Riesz basis of `L²(K)`. -/
def Good (K : Set (E^d)) : Prop :=
  ∃ (ι : Type) (ξ : ι → E^d), IsRieszFamily (volume.restrict K) (fun i => e (ξ i)) ∧ LocBessel ξ

/-! ### Elementary facts -/

theorem sqrt_integral_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ x, ‖f x + g x‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have h := eLpNorm_add_le (f := f) (g := g) (μ := μ) (p := 2) (by norm_num)
  have hfg : MemLp (fun x => f x + g x) 2 μ := hf.add hg
  have e1 : eLpNorm (f + g) 2 μ = eLpNorm (fun x => f x + g x) 2 μ := rfl
  rw [e1, eLpNorm_two_eq_ofReal_sqrt hfg, eLpNorm_two_eq_ofReal_sqrt hf,
    eLpNorm_two_eq_ofReal_sqrt hg,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

theorem integrableOn_norm_sum_e_sq {K : Set (E^d)} (hKb : Bornology.IsBounded K) (S : Finset ι)
    (c : ι → ℂ) (ξ : ι → E^d) :
    IntegrableOn (fun x => ‖∑ i ∈ S, c i * e (ξ i) x‖ ^ 2) K := by
  have hcont : Continuous fun x => ‖∑ i ∈ S, c i * e (ξ i) x‖ ^ 2 := by
    have : Continuous fun x => ∑ i ∈ S, c i * e (ξ i) x :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_e _)
    exact (continuous_norm.comp this).pow 2
  exact (hcont.continuousOn.integrableOn_compact hKb.isCompact_closure).mono_set subset_closure

/-! ### From good sets to Riesz bases -/

theorem IsRieszFamily.injective_of_e {K : Set (E^d)} {ξ : ι → E^d}
    (h : IsRieszFamily (volume.restrict K) (fun i => e (ξ i))) : Function.Injective ξ := by
  classical
  obtain ⟨α, β, hα, -, hb⟩ := h.bounds
  intro i j hij
  by_contra hne
  set c : ι → ℂ := fun k => if k = i then 1 else if k = j then -1 else 0 with hc
  have hsum : ∀ x, ∑ k ∈ ({i, j} : Finset ι), c k * e (ξ k) x = 0 := by
    intro x
    rw [Finset.sum_pair hne]
    simp [hc, Ne.symm hne, hij]
  have hcn : ∑ k ∈ ({i, j} : Finset ι), ‖c k‖ ^ 2 = 2 := by
    rw [Finset.sum_pair hne]
    simp [hc, Ne.symm hne]
    norm_num
  have := (hb {i, j} c).1
  simp only [hsum, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, hcn] at this
  linarith

/-- A good set admits a Riesz basis of exponentials (Lemma `lem:famset`). -/
theorem Good.admits {K : Set (E^d)} (h : Good K) : AdmitsRieszBasisOfExponentials K := by
  obtain ⟨ι, ξ, hR, -⟩ := h
  have hinj := hR.injective_of_e
  refine ⟨Set.range ξ, ?_⟩
  rw [isRieszBasisOfExponentials_iff]
  have h2 := hR.comp_equiv (Equiv.ofInjective ξ hinj).symm
  refine h2.congr (funext fun η => ?_)
  rw [Equiv.apply_ofInjective_symm hinj η]

/-- Null sets are good (Lemma `lem:nullgood`). -/
theorem good_of_volume_eq_zero {K : Set (E^d)} (hK : volume K = 0) : Good K := by
  have hμ : volume.restrict K = 0 := Measure.restrict_eq_zero.2 hK
  refine ⟨Empty, Empty.elim, ⟨inferInstance, fun i => i.elim, ?_, 1, 1, one_pos, le_rfl,
    fun S c => ?_⟩, ?_⟩
  · intro f _ _
    rw [hμ]
    exact ae_zero.symm ▸ Filter.eventually_bot
  · simp [Finset.eq_empty_of_isEmpty S, hμ]
  · intro K' _ _
    exact ⟨0, le_rfl, fun S c => by simp [Finset.eq_empty_of_isEmpty S]⟩

/-! ### Affine maps -/

theorem isRieszFamily_preimage_affine (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d) {K : Set (E^d)}
    {ξ : ι → E^d} (h : IsRieszFamily (volume.restrict K) (fun i => e (ξ i))) :
    IsRieszFamily (volume.restrict ((fun x => A x + b) ⁻¹' K))
      (fun i => e (ContinuousLinearMap.adjoint (A : (E^d) →L[ℝ] (E^d)) (ξ i))) := by
  set T := affineMeasurableEquiv A b with hT
  set B := ContinuousLinearMap.adjoint (A : (E^d) →L[ℝ] (E^d)) with hB_def
  set c := ENNReal.ofReal |(LinearMap.det (A.toLinearEquiv : (E^d) →ₗ[ℝ] (E^d)))⁻¹| with hc_def
  have hdet : LinearMap.det (A.toLinearEquiv : (E^d) →ₗ[ℝ] (E^d)) ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hc0 : c ≠ 0 := by
    rw [hc_def, Ne, ENNReal.ofReal_eq_zero, not_le, abs_pos]
    exact inv_ne_zero hdet
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have h1 := (isRieszFamily_smul_measure_iff hc0 hc _).2 h
  have hmeas : c • volume.restrict K = Measure.map T (volume.restrict (T ⁻¹' K)) := by
    rw [← Measure.restrict_smul, ← MeasurableEquiv.restrict_map, coe_affineMeasurableEquiv,
      map_affine_volume]
  rw [hmeas, isRieszFamily_map_iff T.measurableEmbedding] at h1
  have h2 : (fun i => e (ξ i) ∘ T) = fun i x => e (ξ i) b * e (B (ξ i)) x := by
    funext i x
    simp only [Function.comp_apply, coe_affineMeasurableEquiv, hT, hB_def]
    exact e_affine A b (ξ i) x
  rw [h2, isRieszFamily_mul_unimodular_iff _ (fun i => norm_e _ _)] at h1
  exact h1

theorem integral_comp_linear (A : (E^d) ≃L[ℝ] (E^d)) (K : Set (E^d)) (F : (E^d) → ℝ) :
    ∫ x in K, F (A x) =
      (ENNReal.ofReal |(LinearMap.det (A.toLinearEquiv : (E^d) →ₗ[ℝ] (E^d)))⁻¹|).toReal *
        ∫ y in A '' K, F y := by
  set T : (E^d) ≃ᵐ (E^d) := A.toHomeomorph.toMeasurableEquiv with hT
  have hTA : ⇑T = ⇑A := rfl
  have hmap : Measure.map T volume =
      ENNReal.ofReal |(LinearMap.det (A.toLinearEquiv : (E^d) →ₗ[ℝ] (E^d)))⁻¹| • volume := by
    have h := map_affine_volume A 0
    simp only [add_zero] at h
    rw [hTA]
    exact h
  have hpre : T ⁻¹' (A '' K) = K := by
    rw [hTA]
    exact Set.preimage_image_eq K A.injective
  have h1 : (Measure.map T volume).restrict (A '' K) = (volume.restrict K).map T := by
    rw [MeasurableEquiv.restrict_map, hpre]
  have h2 : ∫ x in K, F (A x) = ∫ y, F y ∂((volume.restrict K).map T) := by
    rw [integral_map_equiv T]; rfl
  rw [h2, ← h1, hmap, Measure.restrict_smul, integral_smul_measure, smul_eq_mul]

/-- Linear changes of variables preserve local Besselness (Lemma `lem:affgood`). -/
theorem LocBessel.adjoint (A : (E^d) ≃L[ℝ] (E^d)) {ξ : ι → E^d} (h : LocBessel ξ) :
    LocBessel (fun i => ContinuousLinearMap.adjoint (A : (E^d) →L[ℝ] (E^d)) (ξ i)) := by
  intro K hK hKb
  have hAK : MeasurableSet (A '' K) := by
    have := (A.toHomeomorph.toMeasurableEquiv).measurableSet_image (s := K)
    exact this.2 hK
  have hAKb : Bornology.IsBounded (A '' K) :=
    (A : (E^d) →L[ℝ] (E^d)).lipschitzWith.isBounded_image hKb
  obtain ⟨β, hβ0, hβ⟩ := h (A '' K) hAK hAKb
  set c := (ENNReal.ofReal |(LinearMap.det (A.toLinearEquiv : (E^d) →ₗ[ℝ] (E^d)))⁻¹|).toReal
  refine ⟨c * β, mul_nonneg ENNReal.toReal_nonneg hβ0, fun S c' => ?_⟩
  have hpt : ∀ x, ‖∑ i ∈ S, c' i *
      e (ContinuousLinearMap.adjoint (A : (E^d) →L[ℝ] (E^d)) (ξ i)) x‖ ^ 2 =
      (fun y => ‖∑ i ∈ S, c' i * e (ξ i) y‖ ^ 2) (A x) := by
    intro x
    simp only
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have := e_affine A 0 (ξ i) x
    rw [add_zero, e_zero_right, one_mul] at this
    rw [this]
  simp_rw [hpt]
  have hcv := integral_comp_linear A K (fun y => ‖∑ i ∈ S, c' i * e (ξ i) y‖ ^ 2)
  rw [hcv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hβ S c') ENNReal.toReal_nonneg

/-- Good sets are preserved by preimages under invertible affine maps (Lemma `lem:affgood`). -/
theorem Good.preimage_affine (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d) {K : Set (E^d)} (h : Good K) :
    Good ((fun x => A x + b) ⁻¹' K) := by
  obtain ⟨ι, ξ, hR, hB⟩ := h
  exact ⟨ι, _, isRieszFamily_preimage_affine A b hR, hB.adjoint A⟩

theorem Good.image_affine (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d) {K : Set (E^d)} (h : Good K) :
    Good ((fun x => A x + b) '' K) := by
  rw [image_affine_eq_preimage]
  exact h.preimage_affine _ _

/-! ### Locally Bessel families -/

/-- Perturbations preserve local Besselness (Lemma `lem:locbessel`(b)). -/
theorem LocBessel.perturb {ξ ζ : ι → E^d} (h : LocBessel ξ) {ε : ℝ} (hε : 0 ≤ ε)
    (hζ : ∀ i j, |ζ i j - ξ i j| ≤ ε) : LocBessel ζ := by
  intro K hK hKb
  obtain ⟨β, hβ0, hβ⟩ := h K hK hKb
  obtain ⟨R, hR⟩ := hKb.subset_closedBall 0
  set μ := volume.restrict K with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hKb.measure_lt_top.ne
  have hbox : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ |R| := by
    refine ae_restrict_of_forall_mem hK fun x hx j => ?_
    have h1 := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact (abs_coord_le_norm x j).trans (h1.trans (le_abs_self R))
  set θ := Real.exp (2 * π * |R| * ε) ^ d - 1 with hθ
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (one_le_pow₀ (Real.one_le_exp (by positivity)))
  refine ⟨((1 + θ) * Real.sqrt β) ^ 2, by positivity, fun S c => ?_⟩
  set C := ∑ i ∈ S, ‖c i‖ ^ 2 with hC
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => sq_nonneg _
  have hU : ∀ c : ι → ℂ, eLpNorm (fun x => ∑ i ∈ S, c i * e (ξ i) x) 2 μ ≤
      ENNReal.ofReal (Real.sqrt β * Real.sqrt (∑ i ∈ S, ‖c i‖ ^ 2)) := by
    intro c
    rw [eLpNorm_two_eq_ofReal_sqrt (memLp_sum_e μ S c ξ), ← Real.sqrt_mul hβ0]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hβ S c))
  have hdiff : Real.sqrt (∫ x, ‖∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)‖ ^ 2 ∂μ) ≤
      θ * Real.sqrt β * Real.sqrt C :=
    sqrt_integral_le_of_eLpNorm_le (memLp_sum_e_sub μ S c ξ ζ) (by positivity)
      (eLpNorm_perturb μ (abs_nonneg R) hε (Real.sqrt_nonneg β) hbox ξ ζ hζ S hU c)
  have hA : Real.sqrt (∫ x, ‖∑ i ∈ S, c i * e (ξ i) x‖ ^ 2 ∂μ) ≤ Real.sqrt β * Real.sqrt C := by
    rw [← Real.sqrt_mul hβ0]; exact Real.sqrt_le_sqrt (hβ S c)
  have hsplit : ∀ x, ∑ i ∈ S, c i * e (ζ i) x =
      (∑ i ∈ S, c i * e (ξ i) x) + ∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x) := by
    intro x; simp [mul_sub]
  have htri := sqrt_integral_add_le (memLp_sum_e μ S c ξ) (memLp_sum_e_sub μ S c ξ ζ)
  simp_rw [← hsplit] at htri
  have hfin : Real.sqrt (∫ x, ‖∑ i ∈ S, c i * e (ζ i) x‖ ^ 2 ∂μ) ≤
      (1 + θ) * Real.sqrt β * Real.sqrt C := by nlinarith
  have hI0 : 0 ≤ ∫ x, ‖∑ i ∈ S, c i * e (ζ i) x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2
  rw [Real.sq_sqrt hI0] at this
  calc ∫ x, ‖∑ i ∈ S, c i * e (ζ i) x‖ ^ 2 ∂μ ≤ ((1 + θ) * Real.sqrt β * Real.sqrt C) ^ 2 := this
    _ = ((1 + θ) * Real.sqrt β) ^ 2 * C := by rw [mul_pow, Real.sq_sqrt hC0]

/-- The union of two locally Bessel families is locally Bessel (Lemma `lem:locbessel`(c)). -/
theorem LocBessel.sum {ι₁ ι₂ : Type*} {ξ₁ : ι₁ → E^d} {ξ₂ : ι₂ → E^d} (h₁ : LocBessel ξ₁)
    (h₂ : LocBessel ξ₂) : LocBessel (Sum.elim ξ₁ ξ₂) := by
  intro K hK hKb
  obtain ⟨β₁, hβ₁0, hβ₁⟩ := h₁ K hK hKb
  obtain ⟨β₂, hβ₂0, hβ₂⟩ := h₂ K hK hKb
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKb.measure_lt_top.ne
  refine ⟨2 * (β₁ + β₂), by positivity, fun S c => ?_⟩
  set A := fun x => ∑ i ∈ S.toLeft, c (Sum.inl i) * e (ξ₁ i) x with hAdef
  set B := fun x => ∑ i ∈ S.toRight, c (Sum.inr i) * e (ξ₂ i) x with hBdef
  have hsplit : ∀ x, ∑ i ∈ S, c i * e (Sum.elim ξ₁ ξ₂ i) x = A x + B x := by
    intro x
    conv_lhs => rw [← S.toLeft_disjSum_toRight]
    rw [Finset.sum_disjSum]
    rfl
  have hcsplit : ∑ i ∈ S, ‖c i‖ ^ 2 =
      ∑ i ∈ S.toLeft, ‖c (Sum.inl i)‖ ^ 2 + ∑ i ∈ S.toRight, ‖c (Sum.inr i)‖ ^ 2 := by
    conv_lhs => rw [← S.toLeft_disjSum_toRight]
    rw [Finset.sum_disjSum]
  simp_rw [hsplit]
  have hpt : ∀ x, ‖A x + B x‖ ^ 2 ≤ 2 * ‖A x‖ ^ 2 + 2 * ‖B x‖ ^ 2 := fun x => by
    have h1 := norm_add_le (A x) (B x)
    have h2 : ‖A x + B x‖ ^ 2 ≤ (‖A x‖ + ‖B x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖A x‖ - ‖B x‖)]
  have hAi : Integrable (fun x => ‖A x‖ ^ 2) (volume.restrict K) :=
    integrableOn_norm_sum_e_sq hKb _ _ ξ₁
  have hBi : Integrable (fun x => ‖B x‖ ^ 2) (volume.restrict K) :=
    integrableOn_norm_sum_e_sq hKb _ _ ξ₂
  have hABi : Integrable (fun x => ‖A x + B x‖ ^ 2) (volume.restrict K) := by
    have := integrableOn_norm_sum_e_sq hKb S c (Sum.elim ξ₁ ξ₂)
    simp_rw [hsplit] at this
    exact this
  have hC1 : 0 ≤ ∑ i ∈ S.toLeft, ‖c (Sum.inl i)‖ ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hC2 : 0 ≤ ∑ i ∈ S.toRight, ‖c (Sum.inr i)‖ ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  calc ∫ x in K, ‖A x + B x‖ ^ 2 ≤ ∫ x in K, (2 * ‖A x‖ ^ 2 + 2 * ‖B x‖ ^ 2) :=
        integral_mono hABi ((hAi.const_mul 2).add (hBi.const_mul 2)) hpt
    _ = 2 * (∫ x in K, ‖A x‖ ^ 2) + 2 * ∫ x in K, ‖B x‖ ^ 2 := by
        rw [integral_add (hAi.const_mul 2) (hBi.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (β₁ * ∑ i ∈ S.toLeft, ‖c (Sum.inl i)‖ ^ 2) +
          2 * (β₂ * ∑ i ∈ S.toRight, ‖c (Sum.inr i)‖ ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hβ₁ _ _) zero_le_two)
          (mul_le_mul_of_nonneg_left (hβ₂ _ _) zero_le_two)
    _ ≤ 2 * (β₁ + β₂) * ∑ i ∈ S, ‖c i‖ ^ 2 := by
        rw [hcsplit]; nlinarith

theorem isBounded_of_abs_coord_le {K : Set (E^d)} (M : ℝ) (h : ∀ x ∈ K, ∀ i, |x i| ≤ M) :
    Bornology.IsBounded K := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt d * |M|, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, |M| ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((h x hx i).trans (le_abs_self M)) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt (d * |M| ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * |M| := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- The lattice `ℤ^d` is locally Bessel (Lemma `lem:locbessel`(a)). -/
theorem locBessel_intVec : LocBessel (intVec (d := d)) := by
  classical
  intro K hK hKb
  obtain ⟨R, hR⟩ := hKb.subset_closedBall 0
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * |R| + 1)
  have hLpos : (0 : ℝ) < L := by linarith [abs_nonneg R]
  have hL0 : (L : ℤ) ≠ 0 := by exact_mod_cast hLpos.ne'
  set a : E^d := WithLp.toLp 2 (fun _ => -|R|) with ha
  set Q : Set (E^d) := {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L} with hQ
  refine ⟨(L : ℝ) ^ d, by positivity, fun S c => ?_⟩
  set F : (E^d) → ℝ := fun x => ‖∑ n ∈ S, c n * e (intVec n) x‖ ^ 2 with hF
  have hKQ : K ⊆ Q := by
    intro x hx i
    have h1 := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := (abs_coord_le_norm x i).trans (h1.trans (le_abs_self R))
    rw [abs_le] at h2
    simp only [ha]
    constructor <;> linarith
  have hQb : Bornology.IsBounded Q :=
    isBounded_of_abs_coord_le (|R| + L) fun x hx i => by
      have := hx i
      simp only [ha] at this
      rw [abs_le]; constructor <;> linarith [abs_nonneg R]
  have hmono : ∫ x in K, F x ≤ ∫ x in Q, F x :=
    setIntegral_mono_set (integrableOn_norm_sum_e_sq hQb S c intVec)
      (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall hKQ)
  -- change of variables `x = L • y + a`
  have hcov : ∫ x in Q, F x = (L : ℝ) ^ d * ∫ y in unitCube d, F ((L : ℝ) • y + a) := by
    have hmem : ∀ y : E^d, (L : ℝ) • y + a ∈ Q ↔ y ∈ unitCube d := by
      intro y
      simp only [hQ, mem_ofPred_eq, unitCube, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine forall_congr' fun i => ?_
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · by_contra hneg; push Not at hneg; nlinarith
        · by_contra hneg; push Not at hneg; nlinarith
      · rintro ⟨h1, h2⟩; constructor <;> nlinarith
    have h1 : ∫ y, Q.indicator F ((L : ℝ) • y + a) =
        |((L : ℝ) ^ Module.finrank ℝ (E^d))⁻¹| • ∫ x, Q.indicator F x := by
      rw [Measure.integral_comp_smul volume (fun z => Q.indicator F (z + a)) (L : ℝ),
        integral_add_right_eq_self (fun z => Q.indicator F z) a]
    have h2 : (fun y => Q.indicator F ((L : ℝ) • y + a)) =
        (unitCube d).indicator (fun y => F ((L : ℝ) • y + a)) := by
      funext y
      by_cases hy : y ∈ unitCube d
      · rw [indicator_of_mem hy, indicator_of_mem ((hmem y).2 hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy ((hmem y).1 h))]
    rw [h2, integral_indicator (measurableSet_unitCube), integral_indicator] at h1
    · rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos hLpos, smul_eq_mul] at h1
      rw [h1]
      field_simp
    · have : Q = ⋂ i, {x : E^d | a i ≤ x i ∧ x i ≤ a i + L} := by ext x; simp [hQ]
      rw [this]
      exact MeasurableSet.iInter fun i => (measurableSet_le measurable_const
        ((measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)).inter
        (measurableSet_le ((measurable_pi_apply i).comp
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable) measurable_const)
  -- the integrand on the unit cube
  have hpt : ∀ y, F ((L : ℝ) • y + a) =
      ‖∑ n ∈ S, (c n * e (intVec n) a) * e (intVec ((L : ℤ) • n)) y‖ ^ 2 := by
    intro y
    simp only [hF]
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [e_add_right]
    have : e (intVec n) ((L : ℝ) • y) = e (intVec ((L : ℤ) • n)) y := by
      simp only [e, inner_smul_right]
      congr 3
      have hv : intVec ((L : ℤ) • n) = (L : ℝ) • intVec n := by
        ext i; simp [intVec]
      rw [hv, inner_smul_left]
      simp
    rw [this]; ring
  have horth : ∀ m n : Fin d → ℤ, ∫ y in unitCube d,
      conj (e (intVec ((L : ℤ) • m)) y) * e (intVec ((L : ℤ) • n)) y =
        if m = n then 1 else 0 := by
    intro m n
    rw [integral_unitCube_conj_e_mul_e]
    have hinj : Function.Injective fun k : Fin d → ℤ => (L : ℤ) • k :=
      smul_right_injective _ hL0
    by_cases hmn : m = n
    · simp [hmn]
    · have h' : (L : ℤ) • m ≠ (L : ℤ) • n := hinj.ne hmn
      rw [ite_eq_right h', ite_eq_right hmn]
  have hUb : Bornology.IsBounded (unitCube d) :=
    isBounded_of_abs_coord_le 1 fun x hx i => by
      have := hx i
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have : IsFiniteMeasure (volume.restrict (unitCube d)) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hφ : ∀ n : Fin d → ℤ, MemLp (e (intVec ((L : ℤ) • n))) 2 (volume.restrict (unitCube d)) :=
    fun n => memLp_e _ _
  have hpar := integral_norm_sum_sq_of_orthonormal hφ horth S (fun n => c n * e (intVec n) a)
  calc ∫ x in K, F x ≤ ∫ x in Q, F x := hmono
    _ = (L : ℝ) ^ d * ∫ y in unitCube d, F ((L : ℝ) • y + a) := hcov
    _ = (L : ℝ) ^ d * ∑ n ∈ S, ‖c n * e (intVec n) a‖ ^ 2 := by
        simp_rw [hpt]; rw [hpar]
    _ = (L : ℝ) ^ d * ∑ n ∈ S, ‖c n‖ ^ 2 := by
        simp [norm_e]

end RieszBases
