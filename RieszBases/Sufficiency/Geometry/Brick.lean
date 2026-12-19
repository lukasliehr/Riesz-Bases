module

public import RieszBases.Sufficiency.Geometry.Counting

@[expose] public section

/-!
# Closed coordinate boxes and their interiors

We allow arbitrary real endpoints. Working with open interiors gives
exact disjointness and local incidence conditions. The closed boxes
differ only along finitely many null coordinate planes.
-/

open Filter Topology MeasureTheory Set Metric
open scoped Pointwise

noncomputable section

namespace RieszBases.Construction

open Criterion Cuts

variable {d : ℕ}

structure Brick (d : ℕ) where
  lo : Fin d → ℝ
  hi : Fin d → ℝ
  lt : ∀ i, lo i < hi i

namespace Brick

variable (R : Brick d)

def carrier : Set (Space d) := box R.lo R.hi

def core : Set (Space d) := {x | ∀ i, R.lo i < x i ∧ x i < R.hi i}

def center : Space d := WithLp.toLp 2 fun i => (R.lo i + R.hi i)/2

theorem center_mem : R.center ∈ R.core := by
  intro i
  change R.lo i < (R.lo i + R.hi i)/2 ∧ (R.lo i + R.hi i)/2 < R.hi i
  constructor <;> linarith [R.lt i]

theorem sub : R.core ⊆ R.carrier := fun _ h i => ⟨(h i).1.le,(h i).2.le⟩

theorem closed : IsClosed R.carrier := by
  have he : R.carrier = ⋂ i, (fun x : Space d => x i) ⁻¹' Icc (R.lo i) (R.hi i) := by
    ext x; simp [carrier,box]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_Icc.preimage (PiLp.continuous_apply _ _ _)

theorem compact : IsCompact R.carrier := by
  have he : R.carrier = (WithLp.toLp 2) '' Icc R.lo R.hi := by
    ext x
    constructor
    · intro h
      exact ⟨x.ofLp,⟨fun i => (h i).1,fun i => (h i).2⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact fun i => ⟨hy.1 i,hy.2 i⟩
  rw [he]
  exact isCompact_Icc.image (PiLp.continuous_toLp _ _)

theorem bounded : Bornology.IsBounded R.carrier := R.compact.isBounded

theorem opened : IsOpen R.core := by
  have he : R.core = ⋂ i, (fun x : Space d => x i) ⁻¹' Ioo (R.lo i) (R.hi i) := by
    ext x; simp [core]
  rw [he]
  exact isOpen_iInter_of_finite fun _ => isOpen_Ioo.preimage (PiLp.continuous_apply _ _ _)

theorem convex : Convex ℝ R.carrier := by
  intro x hx y hy a b ha hb hab i
  simpa only [PiLp.add_apply,PiLp.smul_apply,Set.mem_Icc] using
    (convex_Icc (R.lo i) (R.hi i) (hx i) (hy i) ha hb hab)

theorem interior_eq : interior R.carrier = R.core := by
  refine Set.Subset.antisymm ?_ (interior_maximal R.sub R.opened)
  intro x hx i
  have hc : Continuous (fun t : ℝ => x + t • Relations.dir i) := by fun_prop
  have ht := hc.tendsto 0
  rw [zero_smul,add_zero] at ht
  have hev := ht.eventually (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨r,hr,h0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)))).exists
  obtain ⟨s,hs,hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := 0) (s := Iio (0 : ℝ)))).exists
  have hh := (show x + r • Relations.dir i ∈ R.carrier from hr) i
  have hg := (show x + s • Relations.dir i ∈ R.carrier from hs) i
  simp [Relations.dir] at hh hg
  constructor <;> linarith [show 0 < r from h0,show s < 0 from hs0]

theorem closure_core : closure R.core = R.carrier := by
  rw [← R.interior_eq, R.convex.closure_interior_eq_closure_of_nonempty_interior (by rw [R.interior_eq]; exact ⟨_,R.center_mem⟩),
    R.closed.closure_eq]

theorem core_ae : R.core =ᵐ[volume] R.carrier := by
  rw [← R.interior_eq]
  exact interior_ae_eq_of_null_frontier (R.convex.addHaar_frontier volume)

theorem step : BoxStep R.carrier :=
  ⟨R.bounded,_,(Folding.boxIco_ae_eq_box R.lo R.hi).symm,Folding.rectangular_boxIco _ _⟩

def translate (t : Space d) : Brick d where
  lo i := t i + R.lo i
  hi i := t i + R.hi i
  lt i := add_lt_add_right (R.lt i) _

def opposite : Brick d where
  lo i := -R.hi i
  hi i := -R.lo i
  lt i := neg_lt_neg (R.lt i)

theorem carrier_translate (t : Space d) : (R.translate t).carrier = move t R.carrier := by
  ext x
  rw [mem_move]
  refine forall_congr' fun i => ?_
  simp only [translate,PiLp.sub_apply]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem core_translate (t : Space d) : (R.translate t).core = move t R.core := by
  ext x
  rw [mem_move]
  refine forall_congr' fun i => ?_
  simp only [translate,PiLp.sub_apply]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem carrier_opposite : R.opposite.carrier = -R.carrier := by
  ext x
  change (∀ i, -R.hi i ≤ x i ∧ x i ≤ -R.lo i) ↔ -x ∈ R.carrier
  refine forall_congr' fun i => ?_
  rw [PiLp.neg_apply]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem core_opposite : R.opposite.core = -R.core := by
  ext x
  change (∀ i, -R.hi i < x i ∧ x i < -R.lo i) ↔ -x ∈ R.core
  refine forall_congr' fun i => ?_
  rw [PiLp.neg_apply]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem core_mem_move (t x : Space d) :
    x + t ∈ (R.translate t).core ↔ x ∈ R.core := by
  rw [R.core_translate,mem_move,add_sub_cancel_right]

theorem carrier_mem_move (t x : Space d) :
    x + t ∈ (R.translate t).carrier ↔ x ∈ R.carrier := by
  rw [R.carrier_translate,mem_move,add_sub_cancel_right]

end Brick
end RieszBases.Construction
