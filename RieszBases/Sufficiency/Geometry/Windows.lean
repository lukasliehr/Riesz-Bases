module

public import RieszBases.Sufficiency.Geometry.Centers

@[expose] public section

/-!
# Protecting two exponent sites inside each coordinate facet

The scratch site for coordinate cuts is centered at c. The two protected
sites lie four radii to either side in any other coordinate. Even after
enlargement by two radii they stay apart, outside the scratch neighborhood,
and inside the chart of the original coordinate facet.
-/

open Filter Topology Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion Relations

variable {N d : ℕ} {a r η : ℝ} {P : Set (Space d)} {B : Normal P}

namespace Centers

variable (C : Centers B η) (j : Fin d → Fin d)

def guardPoint (i : Fin d) (b : Bool) : Space d :=
  C.c i + (if b then 4*η else -(4*η)) • dir (j i)

theorem guard_coord (i : Fin d) (b : Bool) (k : Fin d) :
    C.guardPoint j i b k = C.c i k +
      if k = j i then (if b then 4*η else -(4*η)) else 0 := by
  cases b <;> by_cases hk : k = j i <;> simp [guardPoint,dir,hk]

theorem near_guard (i : Fin d) (b : Bool) : Near (4*η) (C.guardPoint j i b) (C.c i) := by
  intro k
  rw [guard_coord]
  have h := C.pos
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem guard_separated (i : Fin d) (x : Space d)
    (hl : Near (2*η) x (C.guardPoint j i false))
    (hr : Near (2*η) x (C.guardPoint j i true)) : False := by
  have h1 := (abs_le.mp (hl (j i))).2
  have h2 := (abs_le.mp (hr (j i))).1
  simp only [guard_coord,ite_true,Bool.false_eq_true,ite_false] at h1 h2
  linarith [C.pos]

theorem chart_of_guard {i : Fin d} {b : Bool} {x : Space d}
    (hx : Near (2*η) x (C.guardPoint j i b)) :
    Near (8*η) x (C.c i) :=
  (hx.trans (C.near_guard j i b)).mono (by linarith [C.pos])

theorem not_test_of_guard {i : Fin d} {b : Bool} {x : Space d}
    (hx : Near (2*η) x (C.guardPoint j i b)) : ¬ C.testZone x := by
  rintro ⟨k,hk⟩
  have hu := C.chart_of_guard j hx
  have hη := C.pos
  rcases eq_or_ne k i with rfl | hne
  · rcases hk with h | h
    · have h1 := abs_le.mp (h (j k))
      have h2 := abs_le.mp (hx (j k))
      rw [guard_coord,ite_eq_left rfl] at h2
      split at h2 <;> linarith
    · have h1 := abs_le.mp (h k)
      have h2 := abs_le.mp (hu k)
      rw [PiLp.neg_apply,C.onFace] at h1
      rw [C.onFace] at h2
      linarith [C.small]
  · have h1 := abs_le.mp (C.margin i k hne)
    have h2 := abs_le.mp (hu k)
    rcases hk with h | h
    · have h3 := abs_le.mp (h k)
      rw [C.onFace] at h3
      linarith
    · have h3 := abs_le.mp (h k)
      rw [PiLp.neg_apply,C.onFace] at h3
      linarith

theorem guards (hd : 3 ≤ d) (a : ℝ) : Nonempty (Guards P (C.enlarged a) η) := by
  have hh (i : Fin d) : ∃ k : Fin d, k ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp [h] at this⟩
    · exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e).symm⟩
  choose j hj using hh
  refine ⟨{
    center := C.guardPoint j
    face := ?_
    margin := ?_
    inside := ?_
    protectedSite := ?_
    separate := C.guard_separated j }⟩
  · intro k b
    rw [guard_coord,ite_eq_right (hj k).symm,add_zero,C.onFace]
  · intro i b k hk
    have hh := abs_le.mp (C.near_guard j i b k)
    have h := abs_le.mp (C.margin i k hk)
    rw [abs_le]
    constructor <;> linarith [C.pos]
  · intro i b z hz h
    exact (C.chart ((C.chart_of_guard j (b := b) (i := i) hz).mono
      (by linarith [C.pos]))).mpr h
  · intro i b z hz h
    rcases h.2 with hm | ht | ho
    · exact hm
    · exact (C.not_test_of_guard j (i := i) (b := b) hz ht).elim
    · exact ((ho i).1 (C.chart_of_guard j (i := i) (b := b) hz)).elim

theorem patch (hd : 3 ≤ d) (hB : Body P r) (s : Scale N r η a) :
    Nonempty (Patch N P (cube0 d a) (C.enlarged a)) := by
  obtain ⟨G⟩ := C.guards hd a
  exact G.patch hB s hd (C.neg_enlarged a) (fun _ hx => hx.1)

end Centers

end RieszBases.Construction
