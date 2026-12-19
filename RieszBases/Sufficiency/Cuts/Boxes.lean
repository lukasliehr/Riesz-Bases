module

public import RieszBases.Sufficiency.Geometry.BoxCharge

@[expose] public section

/-!
# Boolean operations on bounded rectangular step sets
-/
open Set MeasureTheory Filter
open scoped Pointwise

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {d : ℕ} {S T : Set (Space d)}

theorem BoxStep.union (h : BoxStep S) (k : BoxStep T) : BoxStep (S ∪ T) := by
  classical
  obtain ⟨hb,A,he,g,hg⟩ := h
  obtain ⟨kb,B,ke,r,hr⟩ := k
  refine ⟨hb.union kb,A ∪ B,?_,fun i => g i ∪ r i,?_⟩
  · filter_upwards [he,ke] with x hx hy
    exact propext (or_congr (iff_of_eq hx) (iff_of_eq hy))
  · intro x y h
    exact or_congr (hg x y fun i a ha => h i a (Finset.mem_union.mpr (.inl ha)))
      (hr x y fun i a ha => h i a (Finset.mem_union.mpr (.inr ha)))

theorem BoxStep.inter (h : BoxStep S) (k : BoxStep T) : BoxStep (S ∩ T) := by
  classical
  obtain ⟨hb,A,he,g,hg⟩ := h
  obtain ⟨_,B,ke,r,hr⟩ := k
  refine ⟨hb.subset Set.inter_subset_left,A ∩ B,?_,fun i => g i ∪ r i,?_⟩
  · filter_upwards [he,ke] with x hx hy
    exact propext (and_congr (iff_of_eq hx) (iff_of_eq hy))
  · intro x y h
    exact and_congr (hg x y fun i a ha => h i a (Finset.mem_union.mpr (.inl ha)))
      (hr x y fun i a ha => h i a (Finset.mem_union.mpr (.inr ha)))

theorem BoxStep.sdiff (h : BoxStep S) (k : BoxStep T) : BoxStep (S \ T) := by
  classical
  obtain ⟨hb,A,he,g,hg⟩ := h
  obtain ⟨_,B,ke,r,hr⟩ := k
  refine ⟨hb.subset Set.sdiff_subset,A \ B,?_,fun i => g i ∪ r i,?_⟩
  · filter_upwards [he,ke] with x hx hy
    exact propext (and_congr (iff_of_eq hx) (not_congr (iff_of_eq hy)))
  · intro x y h
    exact and_congr (hg x y fun i a ha => h i a (Finset.mem_union.mpr (.inl ha)))
      (not_congr (hr x y fun i a ha => h i a (Finset.mem_union.mpr (.inr ha))))

theorem BoxStep.cut (h : BoxStep S) (i : Fin d) (s : Bool) (a : ℝ) :
    BoxStep {x ∈ S | signed s (x i) ≤ a} := by
  classical
  obtain ⟨hb,A,he,g,hg⟩ := h
  cases s
  · refine ⟨hb.subset (fun _ hx => hx.1),{x ∈ A | -a ≤ x i},?_,
      fun j => insert (-a) (g j),?_⟩
    · filter_upwards [he] with x hx
      exact propext (and_congr (iff_of_eq hx) (by simp [signed,neg_le]))
    · exact fun x y h => and_congr
        (hg x y fun j b hb => h j b (Finset.mem_insert_of_mem hb))
        (h i _ (Finset.mem_insert_self _ _))
  · refine ⟨hb.subset (fun _ hx => hx.1),{x ∈ A | x i < a},?_,
      fun j => insert a (g j),?_⟩
    · filter_upwards [he,ae_coord_ne i a] with x hx hy
      exact propext (and_congr (iff_of_eq hx) (by simp [signed,lt_iff_le_and_ne,hy]))
    · exact fun x y h => and_congr
        (hg x y fun j b hb => h j b (Finset.mem_insert_of_mem hb))
        (by rw [← not_le,← not_le,h i a (Finset.mem_insert_self _ _)])

theorem boxStep_empty : BoxStep (∅ : Set (Space d)) :=
  ⟨Bornology.isBounded_empty,∅,EventuallyEq.rfl,fun _ => ∅,fun _ _ _ => Iff.rfl⟩

end RieszBases.Cuts
