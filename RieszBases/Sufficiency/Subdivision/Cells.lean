module

public import RieszBases.Sufficiency.Subdivision.Partition
public import RieszBases.Sufficiency.Subdivision.Projection

@[expose] public section

/-!
# Uncovered cells above a face

An uncovered grid cell meeting the projected face lies entirely over
its relative interior. This uses relative coverage of the lower faces
and preconnectedness of the cell.
-/

open Filter Topology MeasureTheory Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M : ℝ} {p x : Space d}
  {s : Finset (Placed T M)}

def Clear (s : Finset (Placed T M)) (A : Finset (Plane d)) (U : Tile d) : Prop :=
  ∀ R ∈ s, Touch A R → ∀ y ∈ interior U.carrier, y ∉ cylinder (chart A).keep R.tile

def BoundaryCovered (s : Finset (Placed T M)) (A : Finset (Plane d)) : Prop :=
  ∀ x ∈ T.face A, active T.planes x ≠ A → Covers s x

structure Cell (s : Finset (Placed T M)) (A : Finset (Plane d)) (p : Space d) (U : Tile d) :
    Prop where
  sub : U.carrier ⊆ T.carrier
  full : T.toTile.Full (chart A).keep U
  clear : Clear s A U
  openFace : ∀ x ∈ U.carrier, T.OpenFace A (project A p x)

variable {U : Tile d}

theorem Clear.openFace (hu : Clear s A U) (hc : BoundaryCovered s A)
    (hs : U.carrier ⊆ T.carrier) (hx : x ∈ U.carrier)
    (hf : project A p x ∈ T.face A) : T.OpenFace A (project A p x) := by
  refine ⟨hf.1,?_⟩
  by_contra hn
  have he := (hc _ hf hn).cylinders hf
  have hcl : x ∈ closure (interior U.carrier) := U.closure_interior.symm ▸ hx
  obtain ⟨y,hy,hyi⟩ := mem_closure_iff_nhds.mp hcl _ he
  obtain ⟨R,hR,ht,hr⟩ := hy (hs (interior_subset hyi))
  exact hu R hR ht y hyi hr

theorem Clear.cell (hu : Clear s A U) (hc : BoundaryCovered s A)
    (ha : T.Relevant A) (hp : p ∈ T.face A)
    (hs : U.carrier ⊆ T.carrier) (hfull : T.toTile.Full (chart A).keep U)
    (hx : x ∈ U.carrier) (hf : project A p x ∈ T.face A) :
    Cell s A p U := by
  let L := {y | T.OpenFace A (project A p y)}
  have hm : closure L ⊆ project A p ⁻¹' T.face A :=
    closure_minimal (fun y hy => (show T.OpenFace A (project A p y) from hy).mem)
      (ha.closed.preimage (continuous_project _ _))
  refine ⟨hs,hfull,hu,?_⟩
  have ho : IsOpen L := open_project hp
  exact U.convex.isPreconnected.subset_of_closure_inter_subset ho
    ⟨x,hx,hu.openFace hc hs hx hf⟩ fun y hy => hu.openFace hc hs hy.2 (hm hy.1)

theorem aligned_cylinder {I : Finset (Fin d)} {R : Tile d}
    (hlo : ∀ i ∈ I, U.Aligned (i,R.lo i)) (hhi : ∀ i ∈ I, U.Aligned (i,R.hi i))
    (hx : x ∈ interior U.carrier) (h : x ∈ cylinder I R) : U.carrier ⊆ cylinder I R := by
  intro y hy i hi
  have h₁ := (U.interior_iff x).mp hx i
  have hl : U.hi i ≤ R.lo i ∨ R.lo i ≤ U.lo i := hlo i hi
  have hu : U.hi i ≤ R.hi i ∨ R.hi i ≤ U.lo i := hhi i hi
  rcases hl with h' | h'
  · exact False.elim ((h i hi).1.not_gt (h₁.2.trans_le h'))
  rcases hu with h'' | h''
  · exact ⟨h'.trans (hy i).1,(hy i).2.trans h''⟩
  exact False.elim ((h i hi).2.not_gt (h''.trans_lt h₁.1))

theorem exists_cells (ha : T.Relevant A) (hp : p ∈ T.face A) (hc : BoundaryCovered s A) :
    ∃ C : Finset (Tile d), (∀ U ∈ C, Cell s A p U) ∧
      (∀ U ∈ C, ∀ V ∈ C, U ≠ V → Separated U V) ∧
      ∀ x ∈ T.carrier, project A p x ∈ T.face A →
        (∃ R ∈ s, Touch A R ∧ x ∈ cylinder (chart A).keep R.tile) ∨ ∃ U ∈ C, x ∈ U.carrier := by
  classical
  let I := (chart A).keep
  let sides (R : Placed T M) := I.biUnion fun i => {(i,R.tile.lo i),(i,R.tile.hi i)}
  have hs : ∀ q ∈ s.biUnion sides, q.1 ∈ I := by
    intro q hq
    obtain ⟨R,hR,hr⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> exact hi
  obtain ⟨C,hC,hc'⟩ := grid_exists I (s.biUnion sides) hs T.toTile
  refine ⟨C.filter (Cell s A p),fun U hu => (Finset.mem_filter.mp hu).2,
    fun U hu V hv => hC.sep _ (Finset.mem_filter.mp hu).1 _ (Finset.mem_filter.mp hv).1,?_⟩
  intro x hx hf
  obtain ⟨U,hU,hu⟩ := hC.cover x hx
  by_cases h : Clear s A U
  · exact Or.inr ⟨U,Finset.mem_filter.mpr ⟨hU,h.cell hc ha hp (hC.sub U hU) (hC.full U hU) hu hf⟩,hu⟩
  unfold Clear at h
  push Not at h
  obtain ⟨R,hR,ht,y,hy,hr⟩ := h
  have he (i) (hi : i ∈ I) : U.Aligned (i,R.tile.lo i) ∧ U.Aligned (i,R.tile.hi i) := by
    have H (a : ℝ) (ha : a = R.tile.lo i ∨ a = R.tile.hi i) : U.Aligned (i,a) :=
      hc' _ hU _ (Finset.mem_biUnion.mpr ⟨R,hR,Finset.mem_biUnion.mpr ⟨i,hi,by simpa using ha⟩⟩)
    exact ⟨H _ (.inl rfl),H _ (.inr rfl)⟩
  exact Or.inl ⟨R,hR,ht,aligned_cylinder (fun _ hi => (he _ hi).1)
    (fun _ hi => (he _ hi).2) hy hr hu⟩

end RieszBases.Construction.Subdivision
