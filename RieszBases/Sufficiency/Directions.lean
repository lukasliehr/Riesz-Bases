module

public import RieszBases.Sufficiency.Exponential
public import RieszBases.Toolkit.LpTwist
public import RieszBases.Spectral.Model

@[expose] public section

/-!
# Bounded frequency directions

A bounded displacement field v on an indexed family defines a bounded map
on synthesis operators. In unnormalized coordinates it is the finite sum
of left multiplication by 2πixₖ and right multiplication by diag(vᵢₖ).
Consequently Proposition 4.2 needs only the base columns and the first
derivative columns, with their block relations.
-/

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RieszBases.Multiscale

variable {ι : Type*} [DecidableEq ι] {d : ℕ}

local notation:max "E^" n:max => EuclideanSpace ℝ (Fin n)

private theorem diagonal (v : ι → ℂ) {C : ℝ} (hc : 0 < C) (hv : ∀ i, ‖v i‖ ≤ C) :
    ∃ B : CoeffSpace ι →L[ℂ] CoeffSpace ι, ∀ i, B (coeffUnit i) = v i • coeffUnit i := by
  let T := fun i => (v i / (C : ℂ)) • ContinuousLinearMap.id ℂ ℂ
  have ht : ∀ i z, ‖T i z‖ ≤ ‖z‖ := by
    intro i z
    have h1 : ‖v i / (C : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_le_one hc]
      exact hv _
    rw [show T i z = (v i / (C : ℂ)) • z from rfl, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  refine ⟨(C : ℂ) • lpTwist (Equiv.refl _) T ht, fun i => ?_⟩
  rw [coeffUnit, smul_apply, lpTwist_single, ← lp.single_smul, ← lp.single_smul]
  simp [T, smul_eq_mul]
  rw [mul_div_cancel₀ _ (show (C : ℂ) ≠ 0 by exact_mod_cast hc.ne')]

private theorem multiplier {K : Set (E^d)} (hK : IsCompact K) (f : E^d → ℂ)
    (hf : Continuous f) :
    ∃ A : Lp ℂ 2 (volume.restrict K) →L[ℂ] Lp ℂ 2 (volume.restrict K),
      ∀ y, A y =ᵐ[volume.restrict K] fun x => f x * y x := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hm := hK.isClosed.measurableSet
  have hb : ∀ x, ‖K.indicator f x‖ ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact (hC x hx).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact le_max_right _ _
  refine ⟨mulL2 _ _ (hf.measurable.indicator hm) _ hb, fun y => ?_⟩
  filter_upwards [coeFn_mulL2 (volume.restrict K) _ (hf.measurable.indicator hm) _ hb y,
    ae_restrict_mem hm] with x hx hxK
  rw [hx, Set.indicator_of_mem hxK]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {K : Set (E^d)}

private noncomputable def sandwich (A B : G →L[ℂ] G) :
    (G →L[ℂ] G) →L[ℂ] (G →L[ℂ] G) :=
  (A.postcomp G).comp (B.precomp G)

theorem direction (hK : IsCompact K) (V : CoeffSpace ι ≃L[ℂ] G)
    (W : G ≃L[ℂ] Lp ℂ 2 (volume.restrict K))
    (v : ι → E^d) {C : ℝ} (hc : 0 < C) (hv : ∀ i, ‖v i‖ ≤ C) :
    ∃ L : (G →L[ℂ] G) →L[ℂ] (G →L[ℂ] G), ∀ i (T : G →L[ℂ] G),
      W ((L T) (V (coeffUnit i))) =ᵐ[volume.restrict K]
        fun x => phase (v i) x * W (T (V (coeffUnit i))) x := by
  let f := fun (k : Fin d) (x : E^d) => 2 * Real.pi * Complex.I * (x k : ℂ)
  have hf : ∀ k, Continuous (f k) := by
    intro k
    unfold f
    fun_prop
  choose A hA using fun k => multiplier hK (f k) (hf k)
  have hv' : ∀ (k : Fin d) i, ‖(v i k : ℂ)‖ ≤ C := by
    intro k i
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_coord_le_norm (v i) k).trans (hv i)
  choose B hB using fun k => diagonal (fun i => (v i k : ℂ)) hc (hv' k)
  let A' := fun k => W.symm.toContinuousLinearMap.comp ((A k).comp W.toContinuousLinearMap)
  let B' := fun k => V.toContinuousLinearMap.comp ((B k).comp V.symm.toContinuousLinearMap)
  refine ⟨∑ k, sandwich (A' k) (B' k), ?_⟩
  intro i T
  let y := W (T (V (coeffUnit i)))
  have he (k : Fin d) : W ((sandwich (A' k) (B' k) T) (V (coeffUnit i))) =
      (v i k : ℂ) • A k y := by
    change W (W.symm (A k (W (T (V (B k (V.symm (V (coeffUnit i))))))))) = _
    rw [W.apply_symm_apply, V.symm_apply_apply, hB, map_smul, map_smul, map_smul, map_smul]
  simp only [sum_apply, map_sum, he]
  have hterms : ∀ᵐ x ∂volume.restrict K, ∀ k : Fin d,
      ((v i k : ℂ) • A k y : Lp ℂ 2 (volume.restrict K)) x =
      (v i k : ℂ) * (f k x * y x) := by
    rw [ae_all_iff]
    intro k
    filter_upwards [Lp.coeFn_smul (v i k : ℂ) (A k y), hA k y] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  filter_upwards [hterms, Lp.coeFn_fun_finsetSum Finset.univ
    (fun k => (v i k : ℂ) • A k y)] with x hx hs
  rw [hs]
  simp only [hx, phase, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold f y
  ring

/-- An operator on the model space is determined by the columns in the
original coordinates. -/
theorem eq_of_columns (V : CoeffSpace ι ≃L[ℂ] G)
    (W : G ≃L[ℂ] Lp ℂ 2 (volume.restrict K)) {A B : G →L[ℂ] G}
    (h : ∀ i, W (A (V (coeffUnit i))) =ᵐ[volume.restrict K] W (B (V (coeffUnit i)))) :
    A = B := by
  have he : ∀ i, A (V (coeffUnit i)) = B (V (coeffUnit i)) :=
    fun i => W.injective (Lp.ext (h i))
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := V.surjective x
  have hs := (lp.hasSum_single (p := 2) (by norm_num) y).mapL V.toContinuousLinearMap
  refine (hs.mapL A).unique ?_
  refine (hs.mapL B).congr_fun fun i => ?_
  have hi : (lp.single 2 i (y i) : CoeffSpace ι) = y i • coeffUnit i := by
    rw [coeffUnit, ← lp.single_smul, smul_eq_mul, mul_one]
  simp only [hi, ContinuousLinearEquiv.coe_coe, map_smul, he]

/-- Data from folding, before the perturbation. Apart from the block
conditions, these are identities for the single frequencies ξᵢ and the
linear terms 2πi⟪vⱼᵢ,x⟫ e(ξᵢ,x). -/
structure FoldedSystem (K : Set (E^d)) where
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
  ξ : I → E^d
  v : Fin J → I → E^d
  bounded : ∀ j, ∃ C : ℝ, 0 < C ∧ ∀ i, ‖v j i‖ ≤ C
  base : ∀ i, W (B 0 (V (coeffUnit i))) =ᵐ[volume.restrict K] e (ξ i)
  deriv : ∀ j : Fin J, ∀ i, W (B j.succ (V (coeffUnit i))) =ᵐ[volume.restrict K]
    fun x => phase (v j i) x * e (ξ i) x

attribute [local instance] FoldedSystem.dec FoldedSystem.count FoldedSystem.normed
  FoldedSystem.space FoldedSystem.complete

theorem FoldedSystem.firstOrder (D : FoldedSystem K) (hK : IsCompact K) :
    Nonempty (FirstOrder K) := by
  choose C hc hv using D.bounded
  choose L hL using fun j => direction hK D.V D.W (D.v j) (hc j) (hv j)
  have he (j : Fin D.J) : L j (D.B 0) = D.B j.succ := by
    refine eq_of_columns D.V D.W fun i => ?_
    filter_upwards [hL j i (D.B 0), D.base i, D.deriv j i] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have hb : (Fin.cons (D.B 0) (fun j => L j (D.B 0)) :
      Fin (D.J + 1) → D.G →L[ℂ] D.G) = D.B := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · exact he i
  refine ⟨{ I := D.I, G := D.G, V := D.V, W := D.W, J := D.J, P := D.P,
            A := D.B 0, L := L, blocks := ?_, ξ := D.ξ, v := D.v,
            base := D.base, linear := hL }⟩
  rw [hb]
  exact D.blocks

/-- The operator perturbation and basis construction need no information
about the decomposition beyond the indicated first-order data. -/
theorem FoldedSystem.admits (D : FoldedSystem K) (hK : IsCompact K) :
    AdmitsRieszBasisOfExponentials K := by
  obtain ⟨F⟩ := D.firstOrder hK
  obtain ⟨E⟩ := F.expansion
  exact E.admits

end RieszBases.Multiscale
