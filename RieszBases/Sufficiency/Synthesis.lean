module

public import RieszBases.Sufficiency.Multiscale
public import RieszBases.Planar.LocBessel

@[expose] public section

/-!
# From a synthesis operator to a set of frequencies

The synthesis version of the argument in §4 is adjoint to the analysis
version. The support condition in `Multiscale.Triangular` is unchanged
when rows and columns are exchanged.
-/

open Filter Topology MeasureTheory Set Submodule
open scoped InnerProductSpace ENNReal

namespace RieszBases

noncomputable abbrev CoeffSpace (ι : Type*) := lp (fun _ : ι => ℂ) 2

variable {ι : Type*} [DecidableEq ι]

/-- The coefficient vector supported on a single frequency. -/
noncomputable def coeffUnit (i : ι) : CoeffSpace ι := lp.single 2 i 1

theorem coeffUnit_orthonormal : Orthonormal ℂ (coeffUnit (ι := ι)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [coeffUnit, coeffUnit, lp.inner_single_left, lp.single_apply]
  by_cases h : i = j <;> simp [h, RCLike.inner_apply]

theorem coeffUnit_norm_sq (S : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ S, c i • coeffUnit i‖ ^ 2 = ∑ i ∈ S, ‖c i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), coeffUnit_orthonormal.inner_sum c c S]
  simp_rw [Complex.conj_mul']
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => by norm_cast

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The synthesis implication of the Riesz basis criterion. -/
theorem isRieszBasisLp_of_synthesis [Countable ι] {φ : ι → X → ℂ}
    (T : CoeffSpace ι ≃L[ℂ] Lp ℂ 2 μ) (hc : ∀ i, T (coeffUnit i) =ᵐ[μ] φ i) :
    IsRieszBasisLp μ φ := by
  let A := T.toContinuousLinearMap
  let B := T.symm.toContinuousLinearMap
  let E := fun i => T (coeffUnit i)
  have hD : Dense (span ℂ (range E) : Set (Lp ℂ 2 μ)) := by
    intro x
    obtain ⟨y, rfl⟩ := T.surjective x
    have hs : HasSum (fun i => y i • E i) (T y) := by
      have hh := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) y).mapL A
      have he : ∀ i, y i • E i = A (lp.single 2 i (y i)) := by
        intro i
        change y i • A (lp.single 2 i 1) = _
        rw [← map_smul, ← lp.single_smul, smul_eq_mul, mul_one]
      simp_rw [he]
      exact hh
    apply isClosed_closure.mem_of_tendsto hs
    exact Eventually.of_forall fun s => subset_closure
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (mem_range_self i)))
  let C := ‖B‖ + 1
  have hc1 : 1 ≤ C := le_add_of_nonneg_left (norm_nonneg _)
  have hc0 : 0 < C := zero_lt_one.trans_le hc1
  have hα : 0 < (C ^ 2)⁻¹ := by positivity
  refine ⟨inferInstance, E, hc, hD, (C ^ 2)⁻¹, max ((C ^ 2)⁻¹) (‖A‖ ^ 2),
    hα, le_max_left _ _, ?_⟩
  intro S c
  let y := ∑ i ∈ S, c i • coeffUnit i
  have hE : ∑ i ∈ S, c i • E i = A y := by
    rw [show A y = ∑ i ∈ S, c i • A (coeffUnit i) by simp [y]]
    rfl
  rw [hE, ← coeffUnit_norm_sq]
  constructor
  · have hh : ‖y‖ ≤ C * ‖A y‖ :=
      calc ‖y‖ = ‖B (A y)‖ := by simp [A, B]
        _ ≤ ‖B‖ * ‖A y‖ := B.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith) (norm_nonneg _)
    rw [inv_mul_le_iff₀ (by positivity : 0 < C ^ 2), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hh _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm y) _

variable {d : ℕ}
local notation:max "E^" n:max => EuclideanSpace ℝ (Fin n)

/-- Bijective synthesis gives the original set-based property. In particular
the frequency map need not be assumed injective. -/
theorem admits_of_synthesis [Countable ι] {K : Set (E^d)} (ξ : ι → E^d)
    (T : CoeffSpace ι ≃L[ℂ] Lp ℂ 2 (volume.restrict K))
    (hc : ∀ i, T (coeffUnit i) =ᵐ[volume.restrict K] e (ξ i)) :
    AdmitsRieszBasisOfExponentials K := by
  have hr := (isRieszBasisLp_iff_isRieszFamily _ _).mp (isRieszBasisLp_of_synthesis T hc)
  have hi := hr.injective_of_e
  refine ⟨range ξ, (isRieszBasisOfExponentials_iff _ _).mpr ?_⟩
  refine (hr.comp_equiv (Equiv.ofInjective ξ hi).symm).congr (funext fun η => ?_)
  rw [Equiv.apply_ofInjective_symm hi η]

namespace Multiscale

/-- Synthesis data before the last perturbation step of Proposition 4.2.
Here G is the sum of the kernel complement and the pairs of piece spaces.
The two isomorphisms are the adjoints of Ξ and K₀⁻¹ in paper notation. -/
structure Expansion (K : Set (E^d)) where
  I : Type
  [dec : DecidableEq I]
  [count : Countable I]
  G : Type
  [normed : NormedAddCommGroup G]
  [space : NormedSpace ℂ G]
  [complete : CompleteSpace G]
  V : CoeffSpace I ≃L[ℂ] G
  W : G ≃L[ℂ] Lp ℂ 2 (volume.restrict K)
  J : ℕ
  P : Fin (J+1) → G →L[ℂ] G
  B : Fin (J+1) → G →L[ℂ] G
  blocks : Triangular P B
  m : ℕ
  degree : 2 * 3^J ≤ m
  U : ℝ → G →L[ℂ] G
  cont : ContinuousAt U 0
  freq : ℝ → I → E^d
  columns : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
    W (((∑ j, t ^ (2 * weight j) • B j) + t ^ m • U t) (V (coeffUnit i)))
      =ᵐ[volume.restrict K] e (freq t i)

attribute [local instance] Expansion.dec Expansion.count Expansion.normed Expansion.space
  Expansion.complete

theorem Expansion.admits {K : Set (E^d)} (D : Expansion K) :
    AdmitsRieszBasisOfExponentials K := by
  let A := fun t : ℝ => (∑ j, t ^ (2 * weight j) • D.B j) + t ^ D.m • D.U t
  have hA := D.blocks.eventually_bijective (A := A) D.degree D.cont
    (Eventually.of_forall fun _ => rfl)
  obtain ⟨t, ht, hc⟩ := (hA.and D.columns).exists
  let E := ContinuousLinearEquiv.ofBijective (A t) (LinearMap.ker_eq_bot.mpr ht.1)
    (LinearMap.range_eq_top.mpr ht.2)
  exact admits_of_synthesis (D.freq t) ((D.V.trans E).trans D.W) hc

end Multiscale
end RieszBases
