module

public import RieszBases.Sufficiency.Enlargement.Positions

@[expose] public section

/-!
# Translated remainders for the first block
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision.Decomposition.Positions

open Criterion Relations Cuts

variable {d N K : ℕ} {P : Set (Space d)} {B : Normal P} {ρ ε : ℝ} {D : Decomposition B ρ}
  {E : D.Enlarged K ε} {anchor : Space d} (L : Positions E N anchor)

def dst (i : Fin D.q) : Set (Space d) := {x | x + L.t i ∈ E.piece i}

theorem mem_dst (i : Fin D.q) (x : Space d) : x ∈ L.dst i ↔ x + L.t i ∈ E.piece i := Iff.rfl

theorem dst_eq (i : Fin D.q) : L.dst i = move (-(L.t i)) (E.piece i) := by
  ext x
  rw [mem_dst, mem_move, sub_neg_eq_add]

theorem moved_dst (i : Fin D.q) : move (L.t i) (L.dst i) = E.piece i := by
  rw [dst_eq, move_move, add_neg_cancel, move_zero]

theorem dst_subset {i j : Fin D.q} (h : i.val + 1 = j.val) : L.dst j ⊆ L.dst i := by
  intro x hx
  refine L.nest i j h ⟨x + L.t j,hx,?_⟩
  rw [← L.next _ _ h]
  abel

theorem dst_measurable (i : Fin D.q) : MeasurableSet (L.dst i) :=
  (E.compact i).measurableSet.preimage (measurable_id.add_const _)

theorem dst_bounded (i : Fin D.q) : Bornology.IsBounded (L.dst i) := by
  rw [dst_eq]
  exact bounded_move _ (E.compact i).isBounded

theorem dst_ball {r : ℝ} (h : Metric.ball anchor r ⊆ P ∩ (D.Q D.qLast).carrier) :
    Metric.ball 0 r ⊆ L.dst D.qLast := by
  intro x hx
  rw [mem_dst,L.last]
  exact E.core _ (h (by simpa [Metric.mem_ball] using hx))

theorem dst_zero (h : anchor ∈ P ∩ (D.Q D.qLast).carrier) (i : Fin D.q) :
    (0:Space d) ∈ L.dst i := by
  suffices hh : ∀ k : ℕ, ∀ j : Fin D.q, D.q ≤ j.val + k → (0:Space d) ∈ L.dst j from
    hh D.q i (by omega)
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    by_cases he : j = D.qLast
    · rw [he, mem_dst, zero_add, L.last]
      exact E.core _ h
    let l : Fin D.q := ⟨j.val+1, by have := D.last_val; omega⟩
    exact L.dst_subset (j := l) rfl (ih _ (by dsimp [l]; omega))

theorem t_mem (h : anchor ∈ P ∩ (D.Q D.qLast).carrier) (i : Fin D.q) :
    L.t i ∈ region (E.tests i) := by
  have hh := L.dst_zero h i
  rw [mem_dst, zero_add] at hh
  exact hh.2

theorem dst_cube (h : anchor ∈ P ∩ (D.Q D.qLast).carrier) (hε : D.Narrow ε)
    (i : Fin D.q) : L.dst i ⊆ cube0 d (2 * D.qDiam i) := by
  intro x hx
  have hh := E.near hε ((L.mem_dst i x).mp hx).2 (L.t_mem h i)
  intro j
  simpa only [PiLp.add_apply, add_sub_cancel_right] using hh j

end RieszBases.Construction.Subdivision.Decomposition.Positions
