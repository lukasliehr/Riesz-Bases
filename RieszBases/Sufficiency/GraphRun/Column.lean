module

public import RieszBases.Sufficiency.GraphRun.Retain
public import RieszBases.Sufficiency.GraphRun.Separate

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.GraphRun

open Criterion Relations Cuts Subdivision

variable {d n N K : ℕ} {a b c δ ε η r L : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {T : Tile d}

/-! A sequence of graph windows has no coordinate cuts. The sum of
the discarded layers is computed by telescoping in the periodic quotient. -/

namespace Frame

variable {h : T.Graph B} (F : Frame h L) {t : Space d} {j : Fin F.n}

def start (t : Fin F.n → Space d) (i : Fin F.n) :=
  if hi : i.val = 0 then F.A.carrier else F.U (t ⟨i.val-1,by omega⟩)

def after (t : Fin F.n → Space d) (i : Fin F.n) :=
  if hi : i.val+1 < F.n then t ⟨i.val+1,hi⟩ else t i + T.delta

def last : Fin F.n := ⟨F.n-1,by have := F.pos; omega⟩

def ops (t : Fin F.n → Space d) (i : Fin F.n) := F.op (F.start t i) (t i)

theorem start_sub (t : Fin F.n → Space d) (i) : F.start t i ⊆ F.A.carrier := by
  unfold start
  split
  · exact Set.Subset.rfl
  · exact F.sub_A _

theorem next (t : Fin F.n → Space d) (i j : Fin F.n) (hij : i.val+1 = j.val) :
    F.start t j = F.U (t i) := by
  unfold start
  rw [dite_eq_right (show j.val ≠ 0 by omega)]
  congr 2
  ext
  simp only
  omega

theorem sequence (t : Fin F.n → Space d) :
    Sequence F.A.carrier (F.U (t F.last)) (F.ops t) := by
  refine ⟨fun i hi => ?_,fun i j hij => (F.next t i j hij).symm,fun i hi => ?_⟩
  · exact dite_eq_left hi
  · have he : i = F.last := Fin.ext (by dsimp [last]; omega)
    rw [he]; rfl

theorem after_eq (t : Fin F.n → Space d) (i j : Fin F.n) (hij : i.val+1 = j.val) :
    F.after t i = t j := by
  unfold after
  rw [dite_eq_left (show i.val+1 < F.n by omega),show (⟨i.val+1,_⟩ : Fin F.n) = j from Fin.ext hij]

theorem run (hN : 0 < N) (hm : Disjoint (interior T.carrier) (interior (-T.carrier)))
    (hL : 2*L ≤ min (4*η) (5*a)) (t : Fin F.n → Space d)
    (ht : ∀ i, Position h (F.p i) (t i) L)
    (hd : ∀ i j, i.val+1 = j.val → ⟪h.normal,t i⟫ ≤ ⟪h.normal,t j⟫ ∧
          ∃ z, t j - t i = T.delta + scaled N z) :
    Run C a δ ε K N F.A.carrier (F.U (t F.last)) T.carrier 0 0
      (T.cost P N - tcharge N (F.after t F.last) (F.U (t F.last))) := by
  have hl (i) : (F.ops t i).Legal C a δ ε K := by
    refine F.legal hL (ht i) (F.start_sub _ _) ?_
    by_cases hi : i.val = 0
    · rw [start,dite_eq_left hi]
      exact F.sub_A _
    let j : Fin F.n := ⟨i.val-1,by omega⟩
    have hij : j.val+1 = i.val := by dsimp [j]; omega
    rw [F.next t j i hij]
    exact F.mono (hd j i hij).1
  have hf (x i s) (hx : x ∈ (F.ops t i).out P s) :
      signed s x ∈ (F.col i).carrier := F.fits (ht i) hx.2.1.1
  refine ⟨F.n,F.ops t,F.pos,F.sequence t,hl,
    ae_of_all _ fun x i s hx => F.sub i (hf x i s hx),?_,?_,?_,?_⟩
  · filter_upwards [F.unique hm] with x hx i s j u hi hj
    exact hx i s j u (hf x i s hi) (hf x j u hj)
  · simp [ops,op]
  · simp [ops,op,Op.cost]
  have hc (i) : changeCost N (F.after t i - (F.ops t i).t)
      (move (F.ops t i).t (F.ops t i).dst) =
      changeCost N T.delta (P ∩ (F.col i).carrier) := by
    refine F.change hN (ht i) ?_
    by_cases hi : i.val+1 < F.n
    · rw [after,dite_eq_left hi]; exact (hd i ⟨_,hi⟩ rfl).2
    rw [after,dite_eq_right hi]
    exact ⟨0,by rw [Criterion.scaled_zero,add_zero,add_sub_cancel_left]⟩
  let i₀ : Fin F.n := ⟨0,F.pos⟩
  rw [(F.sequence t).amount_sum F.pos hN (fun i => F.A.bounded.subset (F.start_sub t i)) hl
    (F.after t) (t i₀) (F.after t F.last)
    (fun i hi => by rw [show i = i₀ from Fin.ext hi]; rfl) (F.after_eq t)
    (fun i hi => by rw [show i = F.last from Fin.ext (by dsimp [last]; omega)]),
    tcharge_boxStep hN _ F.A.step,Finset.sum_congr rfl (fun i _ => hc i),F.cost hN]
  abel

end Frame

end RieszBases.Construction.GraphRun
