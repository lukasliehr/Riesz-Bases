module

public import RieszBases.Sufficiency.GraphSplit.Cost
public import RieszBases.Sufficiency.Geometry.Reset

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.GraphRun

open Criterion Relations Cuts Subdivision

variable {d n N K : ℕ} {a b c δ ε η r L : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {T : Tile d}

/-! A finite transversal grid with a common small rectangular window.
Only the differences between cell centers need to be rational. -/

structure Frame (h : T.Graph B) (L : ℝ) where
  n : ℕ
  pos : 0 < n
  len : 0 < L
  w : Fin d → ℝ
  wp : ∀ i, 0 < w i
  wl : ∀ i, w i ≤ L
  vert : w h.k = L
  slope : ∀ i, i ≠ h.k → w i ≤ L/4 / h.slope
  col : Fin n → Tile d
  sub : ∀ i, (col i).carrier ⊆ T.carrier
  sep : ∀ i j, i ≠ j → Subdivision.Separated (col i) (col j)
  cover : ∀ x ∈ T.carrier, ∃ i, x ∈ (col i).carrier
  full : ∀ i, (col i).lo h.k = T.lo h.k ∧ (col i).hi h.k = T.hi h.k
  width : ∀ j i, i ≠ h.k → (col j).width i = 2 * w i
  arith : ∀ i j k, k ≠ h.k → ∃ q : ℚ, (col j).mid k - (col i).mid k - T.delta k = q
  margin : ∀ x ∈ T.carrier, T.lo h.k + 2*L ≤ h.height x ∧ h.height x + 2*L ≤ T.hi h.k

theorem frame (g : T.RationalGraph B) (hL : 0 < L)
    (hm : ∀ x ∈ T.carrier, T.lo g.k + 2*L ≤ g.height x ∧ g.height x + 2*L ≤ T.hi g.k) :
    Nonempty (Frame g.toGraph L) := by
  let h := g.toGraph
  let I := Finset.univ.erase h.k
  let a := fun i => min (T.width i) (min L (L/4 / h.slope))
  have hs : 0 < h.slope := zero_lt_one.trans_le h.slope_ge
  have ha (i) : 0 < a i := lt_min (T.width_pos i) (lt_min hL (by positivity))
  obtain ⟨q⟩ := mesh_exists T I a ha (fun _ => min_le_left _ _)
  let w := fun i => if i = h.k then L else q.step i/2
  have hw (i : Fin d) (hi : i ≠ h.k) : w i ≤ min L (L/4 / h.slope) := by
    have hu : q.step i ≤ 2*a i := q.hi i (by simp [I,hi])
    rw [show w i = q.step i/2 by simp [w,hi]]
    exact (show q.step i / 2 ≤ a i by linarith).trans (min_le_right _ _)
  let e := (Fintype.equivFin q.Key).symm
  have hn : Nonempty q.Key := ⟨fun i => ⟨0,q.pos i⟩⟩
  refine ⟨⟨_,Fintype.card_pos,hL,w,?_,?_,by simp [w,h],
    fun i hi => (le_min_iff.mp (hw i hi)).2,fun j => q.cell (e j),fun j => q.cell_sub _,
    fun i j hne => q.sep (e.injective.ne hne),?_,?_,?_,?_,hm⟩⟩
  · intro i
    unfold w
    split
    · exact hL
    · exact half_pos (q.step_pos _)
  · intro i
    by_cases hi : i = h.k
    · simp [w,hi]
    exact (le_min_iff.mp (hw i hi)).1
  · intro x hx
    obtain ⟨j,hj⟩ := q.cover hx
    exact ⟨e.symm j,by simpa only [Equiv.apply_symm_apply]⟩
  · intro i
    exact q.cell_full (e i) h.k (by simp [I])
  · intro j i hi
    rw [q.cell_width,show w i = q.step i / 2 by simp [w,h,hi]]
    ring
  · intro i j k hk
    obtain ⟨r,hr⟩ := g.width_rat k hk
    obtain ⟨s,hs⟩ := g.shift_rat k hk
    have hv : q.step k = (r:ℝ) / q.count k := by rw [Mesh.step,Tile.width,hr]
    refine ⟨(((e j k).val:ℚ) - (e i k).val) * (r / q.count k) - s,?_⟩
    simp only [Tile.mid,Mesh.cell,WithLp.ofLp_toLp,hv,hs]
    push_cast
    ring

namespace Frame

variable {h : T.Graph B} (F : Frame h L)

def A : Brick d := ⟨fun i => -F.w i,F.w,fun i => neg_lt_self (F.wp i)⟩

theorem center : (0 : Space d) ∈ F.A.core := by
  intro i
  exact ⟨neg_lt_zero.mpr (F.wp _),F.wp _⟩

theorem small : F.A.carrier ⊆ cube0 d L := by
  intro x hx i
  exact (abs_le.mpr (hx i)).trans (F.wl _)

def p (j : Fin F.n) := h.point (F.col j).mid

theorem inner (i) : ⟪h.normal,F.p i⟫ = 1 := h.point_inner _

theorem in_tile (i) : F.p i ∈ T.carrier := h.point_mem (F.sub i (F.col i).mid_mem)

def graph (j : Fin F.n) : (F.col j).Graph B := by
  refine ⟨h.normal,h.mem,h.oblique,h.k,h.nz,
    fun x hx => h.strict x (F.sub _ hx),fun x hx => ?_⟩
  rw [(F.full j).1,(F.full j).2]
  exact h.crosses _ (F.sub _ hx)

theorem cost (hN : 0 < N) :
    ∑ i, changeCost N T.delta (P ∩ (F.col i).carrier) = T.cost P N := by
  let U := fun i => P ∩ (F.col i).carrier
  have ha : ∀ᵐ x ∂volume, ∀ i, x ∈ (F.col i).carrier → x ∈ interior (F.col i).carrier := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(F.col i).ae_interior] with x hx
    exact (iff_of_eq hx).mpr
  have hc : ∀ᵐ x ∂volume, ∑ i, flag (U i) x = 1 * flag (P ∩ T.carrier) x := by
    filter_upwards [ha] with x hx
    rw [one_mul]
    by_cases h : x ∈ P ∩ T.carrier
    · obtain ⟨j,hj⟩ := F.cover x h.2
      rw [Finset.sum_eq_single j,flag_of_mem h,flag_of_mem (show x ∈ U j from ⟨h.1,hj⟩)]
      · intro i _ hne
        exact flag_of_notMem fun hu => disjoint_left.mp (F.sep i j hne) (hx i hu.2) (hx j hj)
      · simp
    rw [flag_of_notMem h]
    exact Finset.sum_eq_zero fun i _ => flag_of_notMem fun hu => h ⟨hu.1,F.sub i hu.2⟩
  simpa only [one_zsmul,Tile.cost] using changeCost_count hN T.delta
    (fun i _ => (F.col i).bounded.subset (show U i ⊆ _ from inter_subset_right))
    (T.bounded.subset inter_subset_right) hc

end Frame

end RieszBases.Construction.GraphRun
