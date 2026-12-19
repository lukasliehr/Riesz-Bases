module

public import RieszBases.Sufficiency.Cuts.Boxes
public import RieszBases.Sufficiency.Criterion.Patterns

@[expose] public section

/-!
# Simple steps in the coordinate charts
-/
open Set MeasureTheory Filter
open scoped Pointwise

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {d : ℕ} {a η : ℝ} {P : Set (Space d)} {B : Normal P} {C : Centers B η}

def Zone (C : Centers B η) (a : ℝ) (i : Fin d) (s : Bool) (x : Space d) :=
  Near η (signed s x) (C.c i) ∧ (signed s x) i ≤ 1 + 5*a

theorem signed_coord (s : Bool) (x : Space d) (i : Fin d) :
    signed s x i = signed s (x i) := by cases s <;> rfl

theorem mem_signed {D : Set (Space d)} (h : ∀ x ∈ D, -x ∈ D)
    (s : Bool) (x : Space d) : signed s x ∈ D ↔ x ∈ D := by
  cases s
  · exact ⟨fun hx => by simpa [signed] using h _ hx,h x⟩
  · rfl

namespace Zone

variable {i : Fin d} {s : Bool} {x : Space d}

theorem chart (h : Zone C a i s x) :
    x ∈ P ↔ signed s (x i) ≤ 1 := by
  rw [← mem_signed B.sym s x,C.chart (h.1.mono (by linarith [C.pos])),signed_coord]

theorem test (h : Zone C a i s x) : C.testZone x := by
  cases s
  · exact ⟨i,.inr h.1⟩
  · exact ⟨i,.inl h.1⟩

theorem opposite (h : Zone C a i s x) : Zone C a i (!s) (-x) := by
  have he : signed (!s) (-x) = signed s x := by cases s <;> simp [signed]
  rwa [Zone,he]

theorem separate (h : Zone C a i s x) (hn : Zone C a i s (-x)) : False := by
  have h₁ := (abs_le.mp (h.1 i)).1
  have h₂ := (abs_le.mp (hn.1 i)).1
  rw [C.onFace] at h₁ h₂
  cases s <;> simp [signed] at h₁ h₂ <;> linarith [C.small]

theorem enlarged (ha : 0 ≤ a) (h : Zone C a i s x) : x ∈ C.enlarged a := by
  by_cases hx : x ∈ P
  · exact C.subset_enlarged ha hx
  have h₁ : 1 < (signed s x) i := by
    rw [signed_coord]; exact not_le.mp (h.chart.not.mp hx)
  let z : Space d := WithLp.toLp 2 (fun k => if k = i then 1 else signed s x k)
  have hz : z ∈ P := by
    have hu : Near η z (C.c i) := by
      intro k
      by_cases hk : k = i
      · simp [z,hk,C.onFace,C.pos.le]
      · simpa [z,hk] using h.1 k
    exact (C.chart (hu.mono (by linarith [C.pos]))).mpr (by simp [z])
  have ht : signed s x ∈ thicken P (5*a) := by
    refine ⟨z,hz,fun k => ?_⟩
    rw [PiLp.sub_apply]
    by_cases hk : k = i
    · simp [z,hk,abs_of_pos (sub_pos.mpr h₁)]
      linarith [h.2]
    · simp [z,hk,ha]
  refine ⟨?_,.inr (.inl h.test)⟩
  exact (mem_signed (D := thicken P (5*a)) (fun w hw => by
    obtain ⟨p,hp,hwp⟩ := hw
    refine ⟨-p,B.sym _ hp,fun k => ?_⟩
    rw [show -w - -p = -(w-p) by abel]
    simpa only [PiLp.neg_apply,abs_neg] using hwp k) s x).mp ht

end Zone

structure State (d : ℕ) where
  U : Set (Space d)
  E : Set (Space d)

namespace State

def start (d : ℕ) (a : ℝ) : State d := ⟨cube0 d a,∅⟩

def occupied (S : State d) (P : Set (Space d)) := P ∪ S.E

def shoot (S : State d) (P : Set (Space d)) (t : Space d) : State d where
  U := {x ∈ S.U | x+t ∈ S.occupied P}
  E := S.E ∪ (move t S.U ∪ -(move t S.U))

theorem shoot_mem (S : State d) (t x : Space d) :
    x ∈ (S.shoot P t).occupied P ↔
      x ∈ S.occupied P ∨ x-t ∈ S.U ∨ -x-t ∈ S.U := by
  simp [shoot,occupied,mem_move,or_assoc]

end State

inductive Reach (C : Centers B η) (a : ℝ) : State d → Prop where
  | start : Reach C a (.start d a)
  | shoot {S : State d} (h : Reach C a S) (t : Space d) (i : Fin d) (s : Bool)
      (hz : ∀ x ∈ S.U, Zone C a i s (x+t)) : Reach C a (S.shoot P t)

namespace Reach

variable {S : State d}

theorem sub (h : Reach C a S) : S.U ⊆ cube0 d a := by
  induction h with
  | start => exact Set.Subset.rfl
  | shoot _ _ _ _ _ ih => exact fun _ hx => ih hx.1

theorem regular (h : Reach C a S) : BoxStep S.U ∧ BoxStep S.E := by
  induction h with
  | start => exact ⟨boxStep_cube0 _ _,boxStep_empty⟩
  | @shoot S h t i s hz ih =>
    have he : (S.shoot P t).U = {x ∈ S.U | signed s (x i) ≤ 1 - signed s (t i)} ∪
        (S.U ∩ move (-t) S.E) := by
      ext x
      by_cases hx : x ∈ S.U
      · simp [State.shoot,State.occupied,hx,(hz x hx).chart,mem_move,sub_neg_eq_add,
          signed_add,le_sub_iff_add_le]
      · simp [State.shoot,hx]
    rw [he]
    have hm := boxStep_move t ih.1
    exact ⟨(ih.1.cut _ _ _).union (ih.1.inter (boxStep_move _ ih.2)),
      ih.2.union (hm.union (boxStep_neg hm))⟩

theorem measurable (h : Reach C a S) : MeasurableSet S.U ∧ MeasurableSet S.E := by
  induction h with
  | start =>
    have hc : IsClosed (cube0 d a) := by
      simp only [cube0,ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
    exact ⟨hc.measurableSet,MeasurableSet.empty⟩
  | @shoot S h t i s hz ih =>
    have hm : MeasurableSet (move t S.U) := by
      rw [show move t S.U = (fun x => x-t) ⁻¹' S.U by ext; simp [mem_move]]
      exact ih.1.preimage (measurable_sub_const t)
    exact ⟨ih.1.inter ((B.compact.isClosed.measurableSet.union ih.2).preimage
      (measurable_add_const t)),ih.2.union (hm.union (hm.preimage measurable_neg))⟩

theorem symmetric (h : Reach C a S) : ∀ x ∈ S.occupied P, -x ∈ S.occupied P := by
  induction h with
  | start => simpa [State.start,State.occupied] using B.sym
  | @shoot S h t i s hz ih =>
    intro x hx
    rw [State.shoot_mem] at hx ⊢
    rw [neg_neg]
    exact hx.elim (fun h => Or.inl (ih x h)) (fun h => Or.inr h.symm)

theorem inside (h : Reach C a S) (ha : 0 ≤ a) :
    S.occupied P ⊆ C.enlarged a ∧ S.E ⊆ {x | C.testZone x} := by
  induction h with
  | start => simpa [State.start,State.occupied] using C.subset_enlarged ha
  | @shoot S h t i s hz ih =>
    have aux {x} (hx : x ∈ move t S.U) : Zone C a i s x := by
      obtain ⟨u,hu,rfl⟩ := hx
      simpa only [add_comm] using hz u hu
    constructor
    · rintro x (hp | h | h | h)
      · exact C.subset_enlarged ha hp
      · exact ih.1 (Or.inr h)
      · exact (aux h).enlarged ha
      · simpa using C.neg_enlarged a _ ((aux h).enlarged ha)
    · rintro x (h | h | h)
      · exact ih.2 h
      · exact (aux h).test
      · simpa using (aux h).opposite.test

end Reach
end RieszBases.Cuts
