module

public import RieszBases.Sufficiency.GraphRun.Frame
public import RieszBases.Sufficiency.GraphRun.Lattice

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.GraphRun

open Criterion Relations Cuts Subdivision

variable {d n N K : ℕ} {a b c δ ε η r L : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {T : Tile d}

/-! The translating box is narrow enough that the graph crosses it
strictly. Its intersection with the body accounts for a full column. -/

namespace Frame

variable {h : T.Graph B} (F : Frame h L) {t : Space d} {j : Fin F.n}

def W (t : Space d) : Tile d where
  lo i := t i - F.w i
  hi i := t i + F.w i
  lt i := by linarith [F.wp i]
  delta := T.delta

theorem window (t : Space d) : (F.W t).carrier = move t F.A.carrier := by
  ext x
  rw [mem_move]
  refine forall_congr' fun i => ?_
  simp only [W,A,PiLp.sub_apply]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem sides (ht : Position h (F.p j) t L) (i) (hi : i ≠ h.k) :
    (F.W t).lo i = (F.col j).lo i ∧ (F.W t).hi i = (F.col j).hi i := by
  have hw := (F.col j).width_half i
  rw [F.width _ _ hi] at hw
  change t i - F.w i = _ ∧ t i + F.w i = _
  rw [ht.fixed _ hi,p,h.point_other _ hi]
  constructor <;> linarith

theorem fits (ht : Position h (F.p j) t L) : (F.W t).carrier ⊆ (F.col j).carrier := by
  apply Tile.sub_of_bounds
  intro i
  by_cases hi : i = h.k
  · subst i
    have hc := abs_le.mp ht.close
    rw [p,h.point_coord] at hc
    have hm := F.margin _ (F.sub j (F.col j).mid_mem)
    simp only [W,F.vert,(F.full j).1,(F.full j).2]
    constructor <;> linarith [F.len]
  exact ⟨(F.sides ht i hi).1.ge,(F.sides ht i hi).2.le⟩

def graphW (ht : Position h (F.p j) t L) : (F.W t).Graph B where
  normal := h.normal
  mem := h.mem
  oblique := h.oblique
  k := h.k
  nz := h.nz
  strict x hx := h.strict x (F.sub _ (F.fits ht hx))
  crosses x hx := by
    have hs : 0 < h.slope := zero_lt_one.trans_le h.slope_ge
    have hi (i) (he : i ≠ h.k) : |x i - (F.col j).mid i| ≤ L/4 / h.slope := by
      have hh := hx i
      change t i - F.w i ≤ x i ∧ x i ≤ t i + F.w i at hh
      rw [ht.fixed _ he,p,h.point_other _ he] at hh
      exact (abs_le.mpr ⟨by linarith,by linarith⟩).trans (F.slope i he)
    have hh := h.slope_bound (div_nonneg (by linarith [F.len]) hs.le) hi
    rw [mul_div_cancel₀ _ hs.ne'] at hh
    have hc := abs_le.mp ht.close
    rw [p,h.point_coord] at hc
    refine ⟨h.height x,?_,h.point_inner _⟩
    simp only [W,F.vert,mem_Ioo]
    constructor <;> linarith [abs_le.mp hh,F.len]

theorem same (hN : 0 < N) (ht : Position h (F.p j) t L) (v : Space d) :
    tcharge N v (P ∩ (F.W t).carrier) = tcharge N v (P ∩ (F.col j).carrier) := by
  apply (F.graphW ht).tcharge_eq (F.graph j) hN v v rfl rfl rfl
  intro i hi
  obtain ⟨hl,hu⟩ := F.sides ht i hi
  rw [hl,hu]
  exact ⟨rfl,rfl⟩

theorem near (ht : Position h (F.p j) t L) {x : Space d} (hx : x ∈ (F.W t).carrier) :
    Near (2*L) x (F.p j) := by
  intro i
  have hb : |x i - t i| ≤ L := by
    rw [F.window,mem_move] at hx
    exact F.small hx i
  have hc : |t i - F.p j i| ≤ L := by
    by_cases hi : i = h.k
    · subst i; exact ht.close.trans (by linarith [F.len])
    rw [ht.fixed _ hi,sub_self,abs_zero]
    exact F.len.le
  exact (abs_sub_le _ (t i) _).trans (by linarith)

theorem allowed (hL : 2*L ≤ min (4*η) (5*a)) (ht : Position h (F.p j) t L) :
    (F.W t).carrier ⊆ C.away ∩ thicken P (5*a) := by
  intro x hx
  have hc := F.near ht hx
  have hp := F.inner j
  have hm := (h.mem_P (F.in_tile j)).mpr hp.le
  obtain ⟨hη,ha⟩ := le_min_iff.mp hL
  refine ⟨fun i => ⟨?_,?_⟩,F.p j,hm,hc.mono ha⟩
  · intro hn
    have hh := (hc.symm.trans hn).mono (by linarith : 2*L+8*η ≤ 12*η)
    exact (C.strict i _ hh _ h.mem (h.oblique i).1).ne hp
  · intro hn
    have hh := (hc.symm.neg.trans hn).mono (by linarith : 2*L+8*η ≤ 12*η)
    have hz := C.strict i _ hh _ (B.neg _ h.mem) (fun he => (h.oblique i).2 (by rw [← he,neg_neg]))
    rw [inner_neg_left,inner_neg_right,neg_neg,hp] at hz
    exact lt_irrefl _ hz

end Frame

end RieszBases.Construction.GraphRun
