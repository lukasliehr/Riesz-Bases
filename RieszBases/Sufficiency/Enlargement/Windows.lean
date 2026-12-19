module

public import RieszBases.Sufficiency.Enlargement.Remainder

@[expose] public section

/-!
# Windows of uniformly controlled size

A point of an oblique facet in each tile serves as the window center.
The radius is four times the larger of the current and preceding
diameters, with the initial coordinate bound used for the first tile.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision.Decomposition

open Criterion Relations Cuts

variable {d q N K : ℕ} {P : Set (Space d)} {B : Normal P} {ρ ε a b η : ℝ} (D : Decomposition B ρ)

def before {X : Type*} (x : X) (f : Fin q → X) (i : Fin q) : X :=
  Fin.cons (α := fun _ => X) x f i.castSucc

theorem before_zero {X : Type*} (x : X) (f : Fin q → X) {i : Fin q} (h : i.val = 0) :
    before x f i = x := by
  rw [before, show i.castSucc = 0 by ext; exact h]
  rfl

theorem before_next {X : Type*} (x : X) (f : Fin q → X) {i j : Fin q} (h : i.val+1 = j.val) :
    before x f j = f i := by
  rw [before, show j.castSucc = i.succ by ext; exact h.symm]
  simp

theorem before_cases (i : Fin q) : i.val = 0 ∨ ∃ j : Fin q, j.val+1 = i.val := by
  by_cases hi : i.val = 0
  · exact Or.inl hi
  exact Or.inr ⟨⟨i.val-1, by omega⟩, by dsimp; omega⟩

theorem oblique_center_exists (i : Fin D.q) :
    ∃ x ∈ (D.Q i).carrier, ∃ n ∈ B.D, Oblique n ∧ x ∈ wall P n := by
  obtain ⟨n,hn,ho,x,hx,he⟩ := D.hits i
  exact ⟨x,hx,n,hn,ho,he⟩

def center (i : Fin D.q) : Space d := (D.oblique_center_exists i).choose

theorem center_mem (i : Fin D.q) : D.center i ∈ (D.Q i).carrier :=
  (D.oblique_center_exists i).choose_spec.1

def radius (b : ℝ) (i : Fin D.q) : ℝ :=
  4 * max (before b D.qDiam i) (D.qDiam i)

def window (b : ℝ) (i : Fin D.q) := {x | Near (D.radius b i) x (D.center i)}

theorem radius_pos (hd : 1 ≤ d) (i : Fin D.q) : 0 < D.radius b i :=
  mul_pos (by norm_num) ((D.qDiam_pos hd i).trans_le (le_max_right _ _))

theorem radius_upper (hb : 0 < b) (hs : ∀ i, 2 * D.qDiam i ≤ b) (i : Fin D.q) :
    D.radius b i ≤ 4*b := by
  have hh (j : Fin D.q) : D.qDiam j ≤ b := by linarith [hs j]
  refine mul_le_mul_of_nonneg_left (max_le ?_ (hh i)) (by norm_num)
  rcases before_cases i with h | ⟨j,h⟩
  · rw [before_zero _ _ h]
  rw [before_next _ _ h]
  exact hh _

theorem window_away (C : Centers B η) (hb : 0 < b) (hs : ∀ i, 2 * D.qDiam i ≤ b)
    (ht : 4*b ≤ min (4*η) (5*a)) (i : Fin D.q) :
    D.window b i ⊆ C.away ∩ thicken P (5*a) := by
  obtain ⟨n,hn,ho,hw⟩ := (D.oblique_center_exists i).choose_spec.2
  change D.center i ∈ wall P n at hw
  have h := (D.radius_upper hb hs i).trans ht
  intro x hx
  change Near (D.radius b i) x (D.center i) at hx
  constructor
  · intro j
    have he : D.radius b i + 8*η ≤ 12*η := by linarith [(le_min_iff.mp h).1]
    constructor
    · intro hy
      exact (C.strict _ _ ((hx.symm.trans hy).mono he) n hn (ho j).1).ne hw.2
    · intro hy
      have hh := C.strict _ _ ((hx.symm.neg.trans hy).mono he) (-n) (B.neg _ hn)
        (fun h => (ho j).2 (by rw [← h, neg_neg]))
      rw [inner_neg_left,inner_neg_right,neg_neg,hw.2] at hh
      exact lt_irrefl _ hh
  · exact ⟨D.center i, hw.1, fun j => (hx.mono (le_min_iff.mp h).2) j⟩

namespace Positions

variable {D} {E : D.Enlarged K ε} {anchor : Space d} (L : Positions E N anchor)

def src (b : ℝ) (i : Fin D.q) := before (cube0 d b) L.dst i

def op (b : ℝ) (i : Fin D.q) : Op d where
  src := L.src b i
  dst := L.dst i
  t := L.t i
  W := D.window b i
  tests := E.tests i
  check := True
  radius := D.radius b i

theorem sequence (b : ℝ) : Sequence (cube0 d b) (L.dst D.qLast) (L.op b) where
  start _ h := before_zero _ _ h
  next _ _ h := (before_next (cube0 d b) L.dst h).symm
  finish i h := congrArg L.dst (Fin.ext (by have := D.last_val; omega))


theorem src_bounded (b : ℝ) (i : Fin D.q) : Bornology.IsBounded (L.src b i) := by
  unfold src
  rcases before_cases i with h | ⟨j,h⟩
  · rw [before_zero _ _ h]
    exact (boxStep_cube0 _ _).1
  rw [before_next _ _ h]
  exact L.dst_bounded j

variable (ha : anchor ∈ P ∩ (D.Q D.qLast).carrier) (hε : D.Narrow ε)

include ha hε

theorem dst_src (hs : ∀ i, 2 * D.qDiam i ≤ b) (i : Fin D.q) :
    L.dst i ⊆ L.src b i := by
  unfold src
  rcases before_cases i with h | ⟨j,h⟩
  · rw [before_zero _ _ h]
    exact fun x hx k => (L.dst_cube ha hε _ hx k).trans (hs _)
  rw [before_next _ _ h]
  exact L.dst_subset h

theorem src_cube (i : Fin D.q) (hb : 0 < b) :
    L.src b i ⊆ cube0 d (2 * before b D.qDiam i) := by
  unfold src
  rcases before_cases i with h | ⟨j,h⟩
  · rw [before_zero _ _ h, before_zero _ _ h]
    exact fun x hx k => (hx k).trans (by linarith)
  rw [before_next _ _ h, before_next _ _ h]
  exact L.dst_cube ha hε _

theorem inside_window (hb : 0 < b) (i : Fin D.q) :
    ∀ x ∈ L.src b i, x+L.t i ∈ D.window b i := by
  intro x hx
  have ht := E.near hε (L.t_mem ha i) (E.contains i (D.center_mem i))
  have hs : Near (2 * before b D.qDiam i) (x + L.t i) (L.t i) := by
    intro k
    rw [PiLp.add_apply, add_sub_cancel_right]
    exact L.src_cube ha hε i hb hx k
  refine (hs.trans ht).mono ?_
  unfold radius
  linarith [le_max_left (before b D.qDiam i) (D.qDiam i),
    le_max_right (before b D.qDiam i) (D.qDiam i)]

omit ha in
theorem test_mem_window (b : ℝ) (i : Fin D.q) :
    region (E.tests i) ⊆ D.window b i := by
  intro x hx
  refine (E.near hε hx (E.contains i (D.center_mem i))).mono ?_
  unfold radius
  linarith [le_max_right (before b D.qDiam i) (D.qDiam i),hε.1,hε.2 i]

omit ha in
theorem op_V (b : ℝ) (i : Fin D.q) : (L.op b i).V = region (E.tests i) :=
  Set.inter_eq_self_of_subset_right (test_mem_window (E := E) hε b i)

theorem legal (C : Centers B η) (hb : 0 < b) (hs : ∀ i, 2 * D.qDiam i ≤ b)
    (ht : 4*b ≤ min (4*η) (5*a)) {K' : ℕ} (hK : K ≤ K') {δ : ℝ}
    (hδ : ∀ i, δ ≤ D.radius b i) (i : Fin D.q) :
    (L.op b i).Legal C a δ ε K' where
  meas := L.dst_measurable i
  window := L.inside_window ha hε hb i
  update x := by
    change x ∈ L.dst i ↔ x ∈ L.src b i ∧ x+L.t i ∈ (L.op b i).V ∧ (True → x+L.t i ∈ P)
    rw [L.op_V hε]
    exact ⟨fun h => ⟨L.dst_src ha hε hs i h,h.2,fun _ => h.1⟩, fun h => ⟨h.2.2 trivial,h.2.1⟩⟩
  away _ := D.window_away C hb hs ht i
  radius _ := hδ i
  near _ := ⟨D.center i, fun _ hx => hx⟩
  feasible _ := (L.op_V hε _ _).symm ▸ ⟨L.t i,L.t_mem ha i⟩
  width := E.width i
  quadrants c hc := (E.quadrants i c hc).trans hK

end Positions

end RieszBases.Construction.Subdivision.Decomposition
