module

public import RieszBases.Sufficiency.GraphRun.Window

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.GraphRun

open Criterion Relations Cuts Subdivision

variable {d n N K : ℕ} {a b c δ ε η r L : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {T : Tile d}

/-! The current remainder is a fixed box cut by a single moving plane.
The lower bound on its distance from the origin is independent of N. -/

namespace Frame

variable {h : T.Graph B} (F : Frame h L) {t : Space d} {j : Fin F.n}

def U (t : Space d) := {x ∈ F.A.carrier | ⟪h.normal,x⟫ ≤ 1 - ⟪h.normal,t⟫}

theorem measurable (t) : MeasurableSet (F.U t) :=
  F.A.closed.measurableSet.inter (measurableSet_le (f := fun x : Space d => ⟪h.normal,x⟫) (g := fun _ => 1 - ⟪h.normal,t⟫) (by fun_prop) measurable_const)

theorem sub_A (t) : F.U t ⊆ F.A.carrier := fun _ hx => hx.1

theorem mono {u v} (h₁ : ⟪h.normal,u⟫ ≤ ⟪h.normal,v⟫) : F.U v ⊆ F.U u :=
  fun _ hx => ⟨hx.1,hx.2.trans (sub_le_sub_left h₁ _)⟩

theorem contains :
    ∃ r > 0, ∀ j t, Position h (F.p j) t L → Metric.ball 0 r ⊆ F.U t := by
  let S := F.A.core ∩ {x | ⟪h.normal,x⟫ < |h.normal h.k| * (L/4)}
  have ho : IsOpen S := F.A.opened.inter (isOpen_lt (by fun_prop) continuous_const)
  have hz : (0 : Space d) ∈ S := by
    refine ⟨F.center,?_⟩
    change ⟪h.normal,(0 : Space d)⟫ < _
    rw [inner_zero_right]
    exact mul_pos (abs_pos.mpr h.nz) (by linarith [F.len])
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho _ hz
  exact ⟨r,hr,fun j t ht x hx =>
    ⟨F.A.sub (hb hx).1,le_trans (le_of_lt (hb hx).2) ht.depth⟩⟩

theorem mem (ht : Position h (F.p j) t L) {x : Space d} (hx : x ∈ F.A.carrier) :
    x ∈ F.U t ↔ x + t ∈ P := by
  have hw : x+t ∈ (F.W t).carrier := by rw [F.window,mem_move,add_sub_cancel_right]; exact hx
  rw [h.mem_P (F.sub _ (F.fits ht hw)),inner_add_right]
  exact (and_iff_right hx).trans le_sub_iff_add_le

theorem moved (ht : Position h (F.p j) t L) :
    move t (F.U t) = P ∩ (F.W t).carrier := by
  ext x
  rw [F.window,mem_inter_iff,mem_move,mem_move]
  by_cases hx : x-t ∈ F.A.carrier
  · rw [F.mem ht hx,sub_add_cancel,and_iff_left hx]
  exact iff_of_false (fun h => hx h.1) (fun h => hx h.2)

theorem change (hN : 0 < N) (ht : Position h (F.p j) t L)
    {u : Space d} (hu : ∃ z, u - t = T.delta + scaled N z) :
    changeCost N (u-t) (move t (F.U t)) = changeCost N T.delta (P ∩ (F.col j).carrier) := by
  obtain ⟨z,hz⟩ := hu
  rw [F.moved ht,hz,changeCost,periodic_tcharge,F.same hN ht,F.same hN ht]
  rfl

def op (S : Set (Space d)) (t : Space d) : Op d :=
  ⟨S,F.U t,t,(F.W t).carrier,∅,True,0⟩

theorem legal (hL : 2*L ≤ min (4*η) (5*a)) (ht : Position h (F.p j) t L)
    {S} (hs : S ⊆ F.A.carrier) (hu : F.U t ⊆ S) :
    (F.op S t).Legal C a δ ε K := by
  have hw (x) (hx : x ∈ S) : x+t ∈ (F.W t).carrier := by
    rw [F.window,mem_move,add_sub_cancel_right]
    exact hs hx
  refine ⟨F.measurable t,hw,?_,fun _ => F.allowed hL ht,?_,?_,?_,?_,?_⟩
  · intro x
    exact ⟨fun hx => ⟨hu hx,⟨hw _ (hu hx),by simp [op]⟩,fun _ =>
      (F.mem ht hx.1).mp hx⟩,fun hx => (F.mem ht (hs hx.1)).mpr (hx.2.2 trivial)⟩
  all_goals simp [op]

end Frame

end RieszBases.Construction.GraphRun
