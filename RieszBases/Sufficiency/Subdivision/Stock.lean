module

public import RieszBases.Sufficiency.Subdivision.Batch
public import RieszBases.Sufficiency.Subdivision.Projection

@[expose] public section

/-!
# Retaining the placing data during the induction over faces
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M h : ℝ} {p : Space d}

structure Stock (T : Parent B) (M : ℝ) where
  batch : Batch d
  seen : Finset (Placed T M)
  valid : batch.Valid B
  mem : ∀ X, X ∈ batch.all ↔ ∃ U ∈ seen, U.tile = X
  displacement : ∀ U ∈ seen, U.tile.delta = T.delta

namespace Stock

def empty (T : Parent B) (M : ℝ) : Stock T M where
  batch := Batch.empty d
  seen := ∅
  valid := Batch.empty_valid B
  mem := by simp [Batch.empty,Batch.all]
  displacement := by simp

variable (q r : Stock T M)

theorem tile_mem {U : Placed T M} (h : U ∈ q.seen) : U.tile ∈ q.batch.all :=
  (q.mem _).mpr ⟨U,h,rfl⟩

theorem subset {X : Tile d} (h : X ∈ q.batch.all) : X.carrier ⊆ T.carrier := by
  obtain ⟨U,hU,rfl⟩ := (q.mem _).mp h
  exact U.sub

theorem delta {X : Tile d} (h : X ∈ q.batch.all) : X.delta = T.delta := by
  obtain ⟨U,hU,rfl⟩ := (q.mem _).mp h
  exact q.displacement _ hU

open Classical in
def append (hs : q.batch.Apart r.batch)
    (hn : ∀ V ∈ r.batch.low, ∀ U ∈ q.batch.low, U.Nests P V) : Stock T M where
  batch := q.batch.append r.batch
  seen := q.seen ∪ r.seen
  valid := q.valid.append r.valid hs hn
  mem X := by
    rw [Batch.mem_append,q.mem,r.mem]
    simp only [Finset.mem_union,or_and_right,exists_or]
  displacement := fun U hu => (Finset.mem_union.mp hu).elim
    (q.displacement U) (r.displacement U)

theorem append_spec (hs : q.batch.Apart r.batch)
    (hn : ∀ V ∈ r.batch.low, ∀ U ∈ q.batch.low, U.Nests P V) :
    ∃ b : Stock T M, b.batch = q.batch.append r.batch ∧
      ∀ R, R ∈ b.seen ↔ R ∈ q.seen ∨ R ∈ r.seen := by
  classical
  exact ⟨q.append r hs hn,rfl,fun _ => Finset.mem_union⟩

end Stock

theorem Covers.mono {s t : Finset (Placed T M)} (hs : Covers s p) (h : s ⊆ t) :
    Covers t p := by
  filter_upwards [hs] with y hy h'
  obtain ⟨U,hU,hu⟩ := hy h'
  exact ⟨U,h hU,hu⟩

end RieszBases.Construction.Subdivision
