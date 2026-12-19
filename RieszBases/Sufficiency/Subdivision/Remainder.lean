module

public import RieszBases.Sufficiency.Subdivision.Induct
public import RieszBases.Sufficiency.Geometry.Counting

@[expose] public section

/-!
# The unassigned remainder is a rectangular step set

Two points away from the finite grid which have the same coordinate
comparisons can be joined by a segment staying in one cell. If that
cell misses every placed box, no oblique wall is met. Coordinate walls
have already been included in the grid.
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations Cuts

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M : ℝ} {x y : Space d}

def occupied (L : List (Tile d)) := {x | ∃ U ∈ L, x ∈ U.carrier}

namespace Stock

variable (q : Stock T M)

open Classical in
def cuts (i : Fin d) : Finset ℝ :=
  {1,-1,T.lo i,T.hi i} ∪ q.seen.biUnion fun U => {U.tile.lo i,U.tile.hi i}

def Generic (x : Space d) : Prop := ∀ i, ∀ b ∈ q.cuts i, x i ≠ b

def Same (x y : Space d) : Prop := ∀ i, ∀ b ∈ q.cuts i, b ≤ x i ↔ b ≤ y i

theorem ae_generic : ∀ᵐ x ∂volume, q.Generic x := by
  unfold Generic
  rw [ae_all_iff]
  intro i
  rw [eventually_all_finset]
  exact fun b _ => ae_coord_ne i b

theorem same_mem (U : Tile d) (hu : ∀ i, U.lo i ∈ q.cuts i ∧ U.hi i ∈ q.cuts i)
    (hx : q.Generic x) (hy : q.Generic y) (h : q.Same x y) :
    x ∈ U.carrier ↔ y ∈ U.carrier := by
  refine forall_congr' fun i => and_congr (h i _ (hu i).1) ?_
  have h₁ := h i _ (hu i).2
  have h₂ := hx i _ (hu i).2
  have h₃ := hy i _ (hu i).2
  exact ⟨fun h₄ => le_of_not_gt fun h₅ => h₂ (le_antisymm h₄ (h₁.mpr h₅.le)),
    fun h₄ => le_of_not_gt fun h₅ => h₃ (le_antisymm h₄ (h₁.mp h₅.le))⟩

theorem same_parent (hx : q.Generic x) (hy : q.Generic y) (h : q.Same x y) :
    x ∈ T.carrier ↔ y ∈ T.carrier :=
  q.same_mem T.toTile (fun i => by simp [cuts]) hx hy h

theorem same_occupied (hx : q.Generic x) (hy : q.Generic y) (h : q.Same x y) :
    x ∈ occupied q.batch.all ↔ y ∈ occupied q.batch.all := by
  refine exists_congr fun U => and_congr_right fun hU => ?_
  obtain ⟨V,hV,rfl⟩ := (q.mem _).mp hU
  refine q.same_mem _ (fun i => ?_) hx hy h
  constructor <;> exact Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨V,hV,by simp⟩)

def chamber (x : Space d) := {y | q.Generic y ∧ q.Same x y}

theorem convex_chamber (x : Space d) : Convex ℝ (q.chamber x) := by
  intro y hy z hz a b ha hb he
  have ht (i) (t) (h : t ∈ q.cuts i) :
      let u := (a • y + b • z) i
      u ≠ t ∧ (t ≤ x i ↔ t ≤ u) := by
    intro u
    by_cases h₀ : t ≤ x i
    · have h₁ := lt_of_le_of_ne ((hy.2 _ _ h).mp h₀) (hy.1 _ _ h).symm
      have h₂ := lt_of_le_of_ne ((hz.2 _ _ h).mp h₀) (hz.1 _ _ h).symm
      have h₃ : t < u := convex_Ioi t h₁ h₂ ha hb he
      exact ⟨h₃.ne',iff_of_true h₀ h₃.le⟩
    · have h₁ := not_le.mp (mt (hy.2 _ _ h).mpr h₀)
      have h₂ := not_le.mp (mt (hz.2 _ _ h).mpr h₀)
      have h₃ : u < t := convex_Iio t h₁ h₂ ha hb he
      exact ⟨h₃.ne,iff_of_false h₀ h₃.not_ge⟩
  exact ⟨fun i t h => (ht _ _ h).1,fun i t h => (ht _ _ h).2⟩

/-- Coverage of all oblique walls inside this parent. -/
def Complete : Prop :=
  ∀ x ∈ T.body, ∀ n ∈ B.D, Oblique n → ⟪n,x⟫ = 1 → x ∈ occupied q.batch.all

theorem complete_of_covers (h : ∀ A ∈ T.relevantSets, ∀ x ∈ T.face A, Covers q.seen x) :
    q.Complete := by
  intro x hx n hn ho he
  have ha : T.Relevant (active T.planes x) :=
    ⟨⟨x,hx,rfl⟩,n,hn,ho,mem_active.mpr ⟨T.normal_mem hn,he⟩⟩
  have hc := h _ ((T.relevantSets_iff _).mpr ha) x ⟨hx,Finset.Subset.refl _⟩
  obtain ⟨U,hU,hu⟩ := hc.self_of_nhds hx.2
  exact ⟨U.tile,q.tile_mem hU,hu⟩

def rest := T.body \ occupied q.batch.all

theorem interior_rest (hc : q.Complete) (hx : q.Generic x) (h : x ∈ q.rest) :
    x ∈ interior P := by
  classical
  refine B.interior_of_strict fun n hn => lt_of_le_of_ne ((B.mem _).mp h.1.1 n hn) ?_
  intro he
  by_cases ho : Oblique n
  · exact h.2 (hc x h.1 n hn ho he)
  unfold Oblique at ho
  push Not at ho
  obtain ⟨i,hi⟩ := ho
  by_cases h₀ : n = dir i
  · rw [h₀,dir_inner] at he
    exact hx i 1 (by simp [cuts]) he
  have h₁ : n = -dir i := hi h₀
  rw [h₁,inner_neg_left,dir_inner] at he
  exact hx i (-1) (by simp [cuts]) (by linarith)

theorem same_rest (hc : q.Complete) (hx : q.Generic x) (hy : q.Generic y)
    (hs : q.Same x y) (h : x ∈ q.rest) : y ∈ q.rest := by
  have hi : q.chamber x ⊆ interior P := by
    have h₁ : (q.chamber x ∩ interior P).Nonempty :=
      ⟨x,⟨hx,fun _ _ _ => Iff.rfl⟩,q.interior_rest hc hx h⟩
    refine (q.convex_chamber x).isPreconnected.subset_of_closure_inter_subset isOpen_interior h₁ ?_
    rintro z ⟨hz,hz',hh⟩
    refine q.interior_rest hc hz' ⟨⟨?_,(q.same_parent hx hz' hh).mp h.1.2⟩,
      mt (q.same_occupied hx hz' hh).mpr h.2⟩
    exact closure_minimal interior_subset B.compact.isClosed hz
  exact ⟨⟨interior_subset (hi ⟨hy,hs⟩),(q.same_parent hx hy hs).mp h.1.2⟩,
    mt (q.same_occupied hx hy hs).mpr h.2⟩

theorem rest_boxStep (hc : q.Complete) : BoxStep q.rest := by
  let S := {y | ∃ x ∈ q.rest, q.Generic x ∧ q.Same x y}
  refine ⟨T.compact.isBounded.subset sdiff_subset,S,?_,q.cuts,?_⟩
  · filter_upwards [q.ae_generic] with y hy
    refine propext ⟨fun h => ⟨y,h,hy,fun _ _ _ => Iff.rfl⟩,?_⟩
    exact fun ⟨x,h,hx,hs⟩ => q.same_rest hc hx hy hs h
  · intro y z h
    exact ⟨fun ⟨x,hx,hg,hs⟩ => ⟨x,hx,hg,fun i b hb => (hs _ _ hb).trans (h i b hb)⟩,
      fun ⟨x,hx,hg,hs⟩ => ⟨x,hx,hg,fun i b hb => (hs _ _ hb).trans (h i b hb).symm⟩⟩

end Stock

end RieszBases.Construction.Subdivision
