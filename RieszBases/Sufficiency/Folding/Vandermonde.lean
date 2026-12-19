module

public import RieszBases.Sufficiency.Folding.Bounds

@[expose] public section

/-!
# The finite Fourier matrices on the sheets of a fold
-/

open MeasureTheory Set Finset Filter Matrix
open scoped ComplexConjugate

noncomputable section
namespace RieszBases.Folding

variable {m n : ℕ}

theorem finite_basis (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    IsRieszFamily Measure.count (fun j i => M i j) := by
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((M.isUnit_iff_isUnit_det).mpr
      (isUnit_iff_ne_zero.mpr hM))
  have hi : Function.Injective (Matrix.toEuclideanLin M) := by
    intro x y he
    exact WithLp.ofLp_injective 2 (hinj (congrArg WithLp.ofLp he))
  let T := (LinearEquiv.ofBijective (Matrix.toEuclideanLin M)
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  let A := ‖T.symm.toContinuousLinearMap‖ ^ 2 + 1
  let B := ‖T.toContinuousLinearMap‖ ^ 2 + 1
  have hA : 0 < A := by unfold A; positivity
  have hb (u : EuclideanSpace ℂ (Fin n)) :
      A⁻¹ * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2 ∧ ‖T u‖ ^ 2 ≤ B * ‖u‖ ^ 2 := by
    constructor
    · have h : ‖u‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T u‖ := by
        simpa using T.symm.toContinuousLinearMap.le_opNorm (T u)
      rw [inv_mul_le_iff₀ hA]
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
    · refine (pow_le_pow_left₀ (norm_nonneg _) (T.toContinuousLinearMap.le_opNorm u) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
  have he (u : Fin n → ℂ) (i : Fin n) : T (WithLp.toLp 2 u) i = ∑ j, u j * M i j := by
    change (M.mulVec u) i = _
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hm (j : Fin n) : MemLp (fun i => M i j) 2 Measure.count := by
    apply (memLp_two_iff_integrable_sq_norm
      (measurable_of_countable _).aestronglyMeasurable).mpr
    exact integrable_count_iff.mpr (hasSum_fintype _).summable
  refine ⟨inferInstance, hm, ?_, A⁻¹, max A⁻¹ B, inv_pos.mpr hA, le_max_left _ _, ?_⟩
  · intro f hf ho
    obtain ⟨u, hu⟩ := T.surjective (WithLp.toLp 2 f)
    have hu' (i : Fin n) : ∑ j, u j * M i j = f i := by
      rw [← he u.ofLp, WithLp.toLp_ofLp, hu]
    have h := integral_conj_sum_mul hm hf Finset.univ u.ofLp
    simp_rw [hu', ho, mul_zero, Finset.sum_const_zero] at h
    have hz : ∫ i, ‖f i‖ ^ 2 ∂Measure.count = 0 := by
      apply Complex.ofReal_injective
      rw [ofReal_integral_norm_sq, h, Complex.ofReal_zero]
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ =>
      sq_nonneg _) (memLp_sq hf)).mp hz
    filter_upwards [h0] with i hi using by simpa using hi
  · intro s c
    let u := fun j => if j ∈ s then c j else 0
    have h1 : ‖WithLp.toLp 2 u‖ ^ 2 = ∑ j ∈ s, ‖c j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, apply_ite]
    have h2 : ‖T (WithLp.toLp 2 u)‖ ^ 2 =
        ∫ i, ‖∑ j ∈ s, c j * M i j‖ ^ 2 ∂Measure.count := by
      rw [EuclideanSpace.norm_sq_eq, integral_count]
      simp [he, u, ite_mul]
    have h := hb (WithLp.toLp 2 u)
    rw [h1, h2] at h
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

theorem finite_subbasis (z : Fin m → ℂ) (hz : Function.Injective z)
    (s : Set (Fin m)) :
    IsRieszFamily (Measure.count.restrict s)
      (fun j : {j : Fin m | j.val < s.ncard} => fun l => z l ^ j.val.val) := by
  classical
  let e : Fin s.ncard ≃ s := (Fintype.equivFinOfCardEq
    (show Fintype.card s = s.ncard by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).symm
  let g : Fin s.ncard → Fin m := fun i => e i
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  have hme : MeasurableEmbedding g :=
    ⟨hg, measurable_of_countable _, fun t _ => (Set.toFinite _).measurableSet⟩
  have gr : Set.range g = s := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
      fun hx => ⟨e.symm ⟨x,hx⟩, by simp [g]⟩⟩
  have hmap : Measure.count.map g = Measure.count.restrict s := by
    ext t ht
    rw [Measure.map_apply hme.measurable ht, Measure.restrict_apply ht,
      ← Measure.count_injective_image hg _, Set.image_preimage_eq_inter_range, gr]
  have hs : s.ncard ≤ m := by
    simpa using Set.ncard_le_ncard (Set.subset_univ s)
  let σ : {j : Fin m | j.val < s.ncard} ≃ Fin s.ncard :=
    { toFun := fun j => ⟨j.val.val, j.property⟩
      invFun := fun i => ⟨i.castLE hs, i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← hmap, isRieszFamily_map_iff hme]
  have h := finite_basis (Matrix.vandermonde (z ∘ g))
    (Matrix.det_vandermonde_ne_zero_iff.mpr (hz.comp hg))
  exact (h.comp_equiv σ).congr (by funext j i; rw [Matrix.vandermonde_apply]; rfl)

end RieszBases.Folding
