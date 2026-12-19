module

public import RieszBases.Sufficiency.Criterion.Kernel
public import RieszBases.Sufficiency.Criterion.Independence

@[expose] public section

/-!
# Cardinality of the independent columns
-/
open Set MeasureTheory Module

noncomputable section
namespace RieszBases.Criterion

variable {d N J : ℕ} {P A Z : Set (Space d)}

theorem Patch.select_ncard (H : Patch N P A Z) (s : Set (Index d)) (hs : s.Finite) :
    (H.select s).ncard = finrank ℂ (Submodule.span ℂ (Steps.mono H '' s)) := by
  let := (hs.subset (H.select_subset s)).fintype
  rw [← H.select_span,Set.image_eq_range,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    finrank_span_eq_card (H.select_independent s)]

namespace Steps

variable (R : Steps d J) (H : Patch N P A Z)

theorem active_eq (y : Space d) :
    R.active H y = Sum.inl '' H.select (fibre N P y) ∪
      ⋃ j, (fun i => Sum.inr (j,i)) '' R.added N j y := by
  ext r
  rcases r with m | ⟨j,i⟩ <;> simp [active]

theorem active_finite (y : Space d) (hp : (fibre N P y).Finite)
    (hd : ∀ j, (R.added N j y).Finite) :
    (R.active H y).Finite := by
  rw [active_eq]
  exact ((hp.subset (H.select_subset _)).image _).union
    (Set.finite_iUnion fun j => (hd j).image _)

theorem active_ncard (hz : P ⊆ Z) (y : Space d)
    (hp : (fibre N P y).Finite) (ha : (fibre N A y).Finite)
    (hd : ∀ j, (R.added N j y).Finite) :
    ((R.active H y).ncard : ℤ) = R.height N P A y := by
  let s := fun j => (fun i => (Sum.inr (j,i) : Row d J)) '' R.added N j y
  let t := (Sum.inl '' H.select (fibre N P y) : Set (Row d J))
  have hs (j : Fin J) : (s j).Finite := (hd j).image _
  have ht : t.Finite := (hp.subset (H.select_subset _)).image _
  have hdis : Disjoint t (⋃ j, s j) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i,_,rfl⟩ h
    obtain ⟨_,_,_,he⟩ := Set.mem_iUnion.mp h
    cases he
  have hpw : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,_,rfl⟩ ⟨b,_,he⟩
    exact hij (congrArg Prod.fst (Sum.inr.inj he)).symm
  have he (j) : (s j).ncard = (R.added N j y).ncard :=
    Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inr.inj h))
  have he' : t.ncard = (H.select (fibre N P y)).ncard :=
    Set.ncard_image_of_injective _ Sum.inl_injective
  rw [active_eq]
  change ((t ∪ ⋃ j, s j).ncard : ℤ) = _
  rw [Set.ncard_union_eq hdis ht (Set.finite_iUnion hs),
    Set.ncard_iUnion_of_finite hs hpw,he',H.select_ncard _ hp, finsum_eq_sum_of_fintype]
  simp_rw [he]
  have hr := H.initial_rank y hz hp ha
  unfold initial at hr
  unfold height
  push_cast
  omega

theorem final_rank (hz : P ⊆ Z) (y : Space d)
    (hp : (fibre N P y).Finite) (ha : (fibre N A y).Finite)
    (hd : ∀ j, (R.added N j y).Finite)
    (hi : ∀ j : Fin J, LinearIndependent ℂ (fun i : R.added N j y =>
      (R.previous H j.castSucc y).mkQ (R.column H j i))) :
    (finrank ℂ (R.previous H (Fin.last J) y) : ℤ) = R.height N P A y := by
  let := (R.active_finite H y hp hd).fintype
  rw [final_span,Set.image_eq_range,finrank_span_eq_card (R.active_independent H y hi),
    ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact R.active_ncard H hz y hp ha hd

end Steps
end RieszBases.Criterion
