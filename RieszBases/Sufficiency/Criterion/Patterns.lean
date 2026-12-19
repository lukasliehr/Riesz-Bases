module

public import RieszBases.Sufficiency.Criterion.Lattice
public import RieszBases.Sufficiency.Criterion.Rank

@[expose] public section

/-!
# Measurability and finiteness of the fibre patterns
-/
open Set MeasureTheory Filter
open scoped Pointwise

noncomputable section
namespace RieszBases.Criterion

variable {d N J : ℕ} {P A Z : Set (Space d)}

theorem signed_involutive {G : Type*} [AddGroup G] (s : Bool) (x : G) :
    signed s (signed s x) = x := by cases s <;> simp [signed]

theorem signed_add {G : Type*} [AddCommGroup G] (s : Bool) (x y : G) :
    signed s (x + y) = signed s x + signed s y := by
  cases s <;> simp [signed,add_comm]

theorem measurable_fibre (hP : MeasurableSet P) (m : Index d) :
    MeasurableSet {y | m ∈ fibre N P y} :=
  hP.preimage (measurable_add_const _)

theorem measurable_select (H : Patch N P A Z) (hN : 0 < N) (hP : IsCompact P)
    (m : Index d) :
    MeasurableSet {y | m ∈ H.select (fibre N P y)} := by
  let T := {t : Finset (Index d) | m ∈ H.select t}
  have eq : {y | m ∈ H.select (fibre N P y)} =
      ⋃ t : T, {y | fibre N P y = (t.val : Set (Index d))} := by
    ext y
    rw [Set.mem_iUnion]
    refine ⟨fun h => ?_, ?_⟩
    · let q := fibre_finite hN hP.isBounded y
      exact ⟨⟨q.toFinset, by simpa [T] using h⟩,q.coe_toFinset.symm⟩
    · rintro ⟨t,ht⟩
      change fibre N P y = (t.val : Set (Index d)) at ht
      rw [Set.mem_ofPred,ht]
      exact t.property
  rw [eq]
  refine MeasurableSet.iUnion fun t => ?_
  have e : {y | fibre N P y = (t.val : Set (Index d))} =
      ⋂ n, {y | n ∈ fibre N P y ↔ n ∈ t.val} := by
    ext y; simp only [Set.mem_ofPred,Set.ext_iff,Set.mem_iInter,Finset.mem_coe]
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  by_cases hn : n ∈ t.val
  · simpa only [hn, iff_true] using measurable_fibre (N := N) hP.isClosed.measurableSet n
  · simp only [hn, iff_false]
    exact (measurable_fibre (N := N) hP.isClosed.measurableSet n).compl

namespace Steps
variable (R : Steps d J) (H : Patch N P A Z)

theorem measurable_added (hm : ∀ j, MeasurableSet (R.U j)) (j : Fin J)
    (i : Bool × Index d) : MeasurableSet {y | i ∈ R.added N j y} := by
  apply ((hm j.castSucc).diff (hm j.succ)).preimage (f := fun y => R.undo N j y i)
  unfold undo signed
  cases i.1 <;> simp <;> fun_prop

theorem measurable_active (hN : 0 < N) (hP : IsCompact P) (h : R.Admissible H)
    (r : Row d J) : MeasurableSet {y | r ∈ R.active H y} := by
  rcases r with m | ⟨j,i⟩
  · exact measurable_select H hN hP m
  · exact R.measurable_added h.measurable j i

theorem added_bounded (hA : Bornology.IsBounded A) (h : R.Admissible H)
    (j : Fin J) (s : Bool) :
    Bornology.IsBounded {w | signed s w - R.t j ∈ R.layer j} := by
  have hD : R.layer j ⊆ A := by
    rw [← h.start]
    exact Set.Subset.trans Set.sdiff_subset (h.nested (Fin.zero_le _))
  have hb := hA.add (Bornology.isBounded_singleton (x := R.t j))
  cases s
  · exact hb.neg.subset fun w hw => ⟨_,hD hw,_,rfl,sub_add_cancel _ _⟩
  · exact hb.subset fun w hw => ⟨_,hD hw,_,rfl,sub_add_cancel _ _⟩

theorem added_eq (N : ℕ) (j : Fin J) (y : Space d) :
    R.added N j y = ⋃ s : Bool, (Prod.mk s) ''
      fibre N {w | signed s w - R.t j ∈ R.layer j} y := by
  ext ⟨s,m⟩
  simp [added,undo,fibre]

theorem added_finite (hN : 0 < N) (hA : Bornology.IsBounded A) (h : R.Admissible H)
    (j : Fin J) (y : Space d) : (R.added N j y).Finite := by
  rw [added_eq]
  exact Set.finite_iUnion fun s =>
    (fibre_finite hN (R.added_bounded H hA h j s) y).image _

theorem added_all_finite (hN : 0 < N) (hA : Bornology.IsBounded A) (h : R.Admissible H)
    (j : Fin J) : (⋃ y ∈ cube N d, R.added N j y).Finite := by
  let S := fun s => {w | signed s w - R.t j ∈ R.layer j}
  let T := fun s => (Prod.mk s) '' ⋃ y ∈ cube N d, fibre N (S s) y
  have hf : (⋃ s, T s).Finite := Set.finite_iUnion fun s =>
    (fibres_finite hN (R.added_bounded H hA h j s)).image _
  apply hf.subset
  rintro ⟨s,m⟩ h
  obtain ⟨y,hy,hi⟩ := Set.mem_iUnion₂.mp h
  exact Set.mem_iUnion.mpr ⟨s,m,Set.mem_iUnion₂.mpr ⟨y,hy,hi⟩,rfl⟩

theorem active_all_finite (hN : 0 < N) (hP : Bornology.IsBounded P)
    (hA : Bornology.IsBounded A) (h : R.Admissible H) :
    (⋃ y ∈ cube N d, R.active H y).Finite := by
  let Q : Set (Row d J) := Sum.inl '' ⋃ y ∈ cube N d, fibre N P y
  let T := fun j => (fun i => (Sum.inr (j,i) : Row d J)) '' ⋃ y ∈ cube N d, R.added N j y
  have hf : (Q ∪ ⋃ j, T j).Finite := ((fibres_finite hN hP).image _).union
    (Set.finite_iUnion fun j => (R.added_all_finite H hN hA h j).image _)
  apply hf.subset
  intro r hr
  obtain ⟨y,hy,hry⟩ := Set.mem_iUnion₂.mp hr
  rcases r with m | ⟨j,i⟩
  · exact Or.inl ⟨m,Set.mem_iUnion₂.mpr ⟨y,hy,H.select_subset _ hry⟩,rfl⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨j,i,Set.mem_iUnion₂.mpr ⟨y,hy,hry⟩,rfl⟩)

end Steps
end RieszBases.Criterion
