module

public import RieszBases.Sufficiency.Criterion.Sampling
public import RieszBases.Sufficiency.Criterion.Independence
public import RieszBases.Sufficiency.Folding.Vandermonde

@[expose] public section

/-!
# Every independent list is sampled by its prefix
-/
open Set MeasureTheory Module Matrix
open scoped ComplexConjugate

noncomputable section
namespace RieszBases.Criterion

variable {d N J : ℕ} {P A Z : Set (Space d)}

theorem finite_columns {ι X : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype ι] (v : ι → X → ℂ) (D : Set ι)
    (hi : LinearIndependent ℂ (fun i : D => v i.val)) (s : ℕ → X)
    (he : ∀ f ∈ Submodule.span ℂ (v '' D), (∀ k < D.ncard, f (s k) = 0) → f = 0) :
    IsRieszFamily (Measure.count.restrict D)
      (fun j : {j : Fin (Fintype.card ι) | j.val < D.ncard} =>
        fun i => conj (v i (s j.val))) := by
  classical
  let e : Fin D.ncard ≃ D := (Fintype.equivFinOfCardEq
    (show Fintype.card D = D.ncard by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq])).symm
  let g : Fin D.ncard → ι := fun i => e i
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  let M := Matrix.of (fun j i : Fin D.ncard => v (g i) (s j))
  have hm : M.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective M.mulVecLin
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro a ha
    let f := ∑ i, a i • v (g i)
    have hf : f ∈ Submodule.span ℂ (v '' D) := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ (e i).property))
    have hz : f = 0 := by
      refine he f hf fun k hk => ?_
      have hh : M.mulVec a ⟨k,hk⟩ = 0 := congrFun ha ⟨k,hk⟩
      simpa [f,M,mulVec,dotProduct,Finset.sum_apply,mul_comm] using hh
    funext i
    exact linearIndependent_iff'.mp (hi.comp _ e.injective) _ a hz i (Finset.mem_univ _)
  have hc : M.conjTranspose.det ≠ 0 := by simpa [Matrix.det_conjTranspose] using hm
  have hme : MeasurableEmbedding g :=
    ⟨hg, measurable_of_countable _, fun t _ => (Set.toFinite _).measurableSet⟩
  have gr : Set.range g = D := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
      fun hx => ⟨e.symm ⟨x,hx⟩, by simp [g]⟩⟩
  have hmap : Measure.count.map g = Measure.count.restrict D := by
    ext t ht
    rw [Measure.map_apply hme.measurable ht, Measure.restrict_apply ht,
      ← Measure.count_injective_image hg _, Set.image_preimage_eq_inter_range, gr]
  have hs : D.ncard ≤ Fintype.card ι := by
    simpa using Set.ncard_le_ncard (Set.subset_univ D)
  let σ : {j : Fin (Fintype.card ι) | j.val < D.ncard} ≃ Fin D.ncard :=
    { toFun := fun j => ⟨j.val.val, j.property⟩
      invFun := fun i => ⟨i.castLE hs, i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← hmap, isRieszFamily_map_iff hme]
  exact ((Folding.finite_basis _ hc).comp_equiv σ).congr (by
    funext j i
    rw [Matrix.conjTranspose_apply]
    rfl)


theorem Patch.prefix_bases (H : Patch N P A Z)
    {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    (v : ι → H.locus → ℂ) (hv : ∀ i, v i ∈ LinearMap.range H.evaluate) :
    ∃ s : ℕ → H.locus, ∀ D : Set ι, LinearIndependent ℂ (fun i : D => v i.val) →
      IsRieszFamily (Measure.count.restrict D)
        (fun j : {j : Fin (Fintype.card ι) | j.val < D.ncard} =>
          fun i => conj (v i (s j.val))) := by
  classical
  let V := fun D : Set ι => Submodule.span ℂ (v '' D)
  have hV (D : Set ι) : V D ≤ LinearMap.range H.evaluate :=
    Submodule.span_le.mpr (Set.image_subset_iff.mpr fun i _ => hv i)
  have hfin (D : Set ι) : FiniteDimensional ℂ (V D) :=
    FiniteDimensional.span_of_finite _ ((Set.toFinite _).image _)
  have hn (D : Set ι) : finrank ℂ (V D) ≤ Fintype.card ι := by
    unfold V
    rw [Set.image_eq_range]
    exact (finrank_range_le_card _).trans (Fintype.card_subtype_le _)
  obtain ⟨s,hs⟩ := H.samples V hV _ hn
  refine ⟨s,fun D hi => finite_columns v D hi s ?_⟩
  intro f hf he
  have hr : finrank ℂ (V D) = D.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    unfold V
    rw [Set.image_eq_range,finrank_span_eq_card hi]
  have h' : (⟨f,hf⟩ : V D) = 0 := by
    apply (hs D).injective
    funext j
    exact he j.val (j.isLt.trans_eq hr)
  exact congrArg Subtype.val h'

theorem Steps.value_eval (R : Steps d J) (H : Patch N P A Z) (r : Row d J) :
    R.value H r ∈ LinearMap.range H.evaluate := by
  rcases r with m | ⟨j,s,n⟩
  · exact ⟨_,H.evaluate_mono m⟩
  · exact Submodule.sum_mem _ (fun l _ => ⟨_,H.evaluate_mono _⟩)

end RieszBases.Criterion
