module

public import RieszBases.Sufficiency.Subdivision.Tile
public import RieszBases.Sufficiency.Cuts.Boxes
public import RieszBases.Sufficiency.Geometry.Counting
public import RieszBases.Sufficiency.Geometry.Incidence

@[expose] public section

/-!
# Regions cut out by coordinate tests

Every cut of nonnegative width is a finite union of closed coordinate
intersections. Intersecting such a cut with a bounded rectangular step
set gives another rectangular step set up to null sets.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations Cuts

variable {d : ℕ}

def region (F : Finset (Cut d)) : Set (Space d) := {x | ∀ c ∈ F, c.accepts x}

theorem continuous_signed (s : Bool) (i : Fin d) :
    Continuous (fun x : Space d => signed s (x i)) := by
  cases s <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem accepts_iff (c : Cut d) (hc : 0 ≤ c.ω) (x : Space d) :
    c.accepts x ↔ signed (c.orient c.axis) (x c.axis) ≤ c.β ∨
      (signed (c.orient c.axis) (x c.axis) ≤ c.β + c.ω ∧
        ∃ a ∈ c.apices, ∀ i, i ≠ c.axis → signed (c.orient i) (x i) ≤ a i) := by
  classical
  by_cases h : c.raised x
  · have hh : ∃ a ∈ c.apices, ∀ i, i ≠ c.axis → signed (c.orient i) (x i) ≤ a i := h
    simp only [Cut.accepts, ite_eq_left h, hh, and_true]
    exact (or_iff_right_of_imp (fun h => h.trans (le_add_of_nonneg_right hc))).symm
  have hh : ¬∃ a ∈ c.apices, ∀ i, i ≠ c.axis → signed (c.orient i) (x i) ≤ a i := h
  simp only [Cut.accepts, ite_eq_right h, hh, and_false, or_false, add_zero]

private theorem isClosed_cut (c : Cut d) (hc : 0 ≤ c.ω) : IsClosed c.region := by
  have he : c.region = {x | signed (c.orient c.axis) (x c.axis) ≤ c.β} ∪
      ({x | signed (c.orient c.axis) (x c.axis) ≤ c.β + c.ω} ∩
        ⋃ a ∈ (c.apices : Set (Space d)), ⋂ i : Fin d, ⋂ _ : i ≠ c.axis,
          {x | signed (c.orient i) (x i) ≤ a i}) := by
    ext x
    simp only [Cut.region, Set.mem_ofPred_eq, accepts_iff _ hc, mem_union, mem_inter_iff,
      mem_iUnion, mem_iInter, Finset.mem_coe, exists_prop]
  rw [he]
  refine (isClosed_le (continuous_signed _ _) continuous_const).union
    ((isClosed_le (continuous_signed _ _) continuous_const).inter
      (c.apices.finite_toSet.isClosed_biUnion fun _ _ => ?_))
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
    (continuous_signed _ _) continuous_const

theorem closed_region (F : Finset (Cut d)) (h : ∀ c ∈ F, 0 ≤ c.ω) : IsClosed (region F) := by
  have he : region F = ⋂ c ∈ F, c.region := by ext; simp [region, Cut.region]
  rw [he]
  exact isClosed_iInter fun c => isClosed_iInter fun hc => isClosed_cut c (h c hc)

private theorem step_forall {I : Type*} (s : Finset I) (f : I → Space d → Prop)
    {S : Set (Space d)} (hS : BoxStep S)
    (h : ∀ i ∈ s, BoxStep {x ∈ S | f i x}) : BoxStep {x ∈ S | ∀ i ∈ s, f i x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hS
  | @insert a s ha ih =>
    have he : {x ∈ S | ∀ i ∈ insert a s, f i x} =
        {x ∈ S | f a x} ∩ {x ∈ S | ∀ i ∈ s, f i x} := by
      ext x; simp [and_assoc, and_left_comm, and_comm]
    rw [he]
    exact (h a (Finset.mem_insert_self _ _)).inter (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem step_exists {I : Type*} (s : Finset I) (f : I → Space d → Prop)
    {S : Set (Space d)} (h : ∀ i ∈ s, BoxStep {x ∈ S | f i x}) :
    BoxStep {x ∈ S | ∃ i ∈ s, f i x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (boxStep_empty (d := d))
  | @insert a s ha ih =>
    have he : {x ∈ S | ∃ i ∈ insert a s, f i x} =
        {x ∈ S | f a x} ∪ {x ∈ S | ∃ i ∈ s, f i x} := by
      ext x; simp [and_or_left]
    rw [he]
    exact (h a (Finset.mem_insert_self _ _)).union (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem step_region {F : Finset (Cut d)} (h : ∀ c ∈ F, 0 ≤ c.ω) {S : Set (Space d)}
    (hS : BoxStep S) : BoxStep (S ∩ region F) := by
  classical
  refine step_forall F (fun c => c.accepts) hS ?_
  intro c hc
  let T := {x ∈ S | signed (c.orient c.axis) (x c.axis) ≤ c.β+c.ω}
  have hT : BoxStep T := hS.cut _ _ _
  let f (a x : Space d) := ∀ i, i ≠ c.axis → signed (c.orient i) (x i) ≤ a i
  have he : {x ∈ S | c.accepts x} =
      {x ∈ S | signed (c.orient c.axis) (x c.axis) ≤ c.β} ∪
      {x ∈ T | ∃ a ∈ c.apices, f a x} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_union, accepts_iff _ (h c hc), T, f]
    tauto
  rw [he]
  refine (hS.cut _ _ _).union (step_exists _ _ ?_)
  intro a _
  have hh := step_forall (Finset.univ.erase c.axis)
    (fun i (x : Space d) => signed (c.orient i) (x i) ≤ a i) hT (fun _ _ => hT.cut _ _ _)
  simpa only [Finset.mem_erase, Finset.mem_univ, and_true, f] using hh

end RieszBases.Construction.Subdivision
