module

public import RieszBases.Sufficiency.Geometry.Partition
public import RieszBases.Sufficiency.Subdivision.Defs

@[expose] public section

/-!
# Lemma 6.1

The input family for the subdivision theorem. The indexing is converted
to Fin n only here. All preceding local constructions keep their natural
finite index sets.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace RieszBases.Construction

open Criterion Subdivision

variable {d n : ℕ} {P : Set (Space d)} {B : Normal P}

theorem Packet.Assembly.families (L : Packet.Assembly B n) : Nonempty (Families P) := by
  classical
  let e := (Fintype.equivFin L.full).symm
  let b := fun i => L.brick (e i).val
  let R := fun i => (⟨(b i).lo,(b i).hi,(b i).lt,L.offset (e i).val⟩ : Tile d)
  have he (i) : (R i).carrier = (b i).carrier := rfl
  refine ⟨{
    n := Fintype.card L.full
    tile := R
    inside := fun i => (L.full_iff _).mp (e i).property
    separate := ?_
    reflected := ?_
    cover := ?_
    cost := ?_ }⟩
  · intro i j h
    rw [he,he,Brick.interior_eq,Brick.interior_eq]
    exact L.separate _ _ (fun hij => h (e.injective (Subtype.ext hij)))
  · intro i j
    rw [he,he,← Brick.carrier_opposite,Brick.interior_eq,Brick.interior_eq,Brick.core_opposite]
    exact L.reflected _ _
  · intro x hx
    obtain ⟨j,hj,h⟩ := L.full_cover x hx
    refine ⟨e.symm ⟨j,hj⟩,?_⟩
    rw [he]
    simpa only [b,Equiv.apply_symm_apply] using h
  · intro N hN
    let f := fun j => changeCost N (L.offset j) (L.piece j)
    have hh : ∑ i, (R i).cost P N = ∑ j ∈ L.full, f j :=
      (Equiv.sum_comp e (fun j => f j.val)).trans (L.full.sum_coe_sort f)
    rw [hh]
    exact L.full_balance hN

/-- Decomposition into paired boxes with the required translated counts.
The identity holds simultaneously for every positive integer mesh. -/
theorem Normal.families (B : Normal P) (hd : 1 ≤ d) : Nonempty (Families P) := by
  obtain ⟨_,⟨L⟩⟩ := Packet.assembly_exists B ⟨0,hd⟩
  exact L.families

end RieszBases.Construction
