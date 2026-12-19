module

public import RieszBases.Sufficiency.GraphRun.Frame

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.GraphRun

open Criterion Relations Cuts Subdivision

variable {d n N K : ℕ} {a b c δ ε η r L : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {T : Tile d}

/-! A closed tiling with disjoint interiors is a disjoint family of
signed footprints outside a common null set. -/

variable {ι : Type} [Countable ι]

theorem signed_interior {S : Set (Space d)} (h : Convex ℝ S) :
    ∀ᵐ x ∂volume, ∀ s : Bool, signed s x ∈ S → signed s x ∈ interior S := by
  have hh := interior_ae_eq_of_null_frontier (h.addHaar_frontier volume)
  filter_upwards [hh,neg_ae hh] with x hx hy s
  cases s
  · exact (iff_of_eq hy).mpr
  · exact (iff_of_eq hx).mpr

theorem unique (U : ι → Tile d)
    (hp : ∀ i j, i ≠ j → Subdivision.Separated (U i) (U j))
    (hm : ∀ i j, Disjoint (interior (U i).carrier) (interior (-(U j).carrier))) :
    ∀ᵐ x ∂volume, ∀ i s j t, signed s x ∈ (U i).carrier → signed t x ∈ (U j).carrier →
      i = j ∧ s = t := by
  filter_upwards [ae_all_iff.mpr (fun i => signed_interior (U i).convex),
    ae_all_iff.mpr (fun i => signed_interior (U i).convex.neg)]
    with x hx hy i s j t hi hj
  by_cases h : s = t
  · subst t
    refine ⟨?_,rfl⟩
    by_contra hne
    exact disjoint_left.mp (hp i j hne) (hx i s hi) (hx j s hj)
  have he : signed s x ∈ -(U j).carrier := by
    change -signed s x ∈ (U j).carrier
    rw [show -signed s x = signed t x by cases s <;> cases t <;> simp_all [signed]]
    exact hj
  exact False.elim (disjoint_left.mp (hm i j) (hx i s hi) (hy j s he))

theorem Frame.unique {h : T.Graph B} (F : Frame h L)
    (hm : Disjoint (interior T.carrier) (interior (-T.carrier))) :
    ∀ᵐ x ∂volume, ∀ i s j t, signed s x ∈ (F.col i).carrier → signed t x ∈ (F.col j).carrier →
      i = j ∧ s = t :=
  GraphRun.unique F.col F.sep fun i j =>
    hm.mono (interior_mono (F.sub i)) (interior_mono fun x hx => @F.sub j (-x) hx)

namespace Family

variable {ρ : ℝ} (D : Decomposition B ρ)

def tiles (s : Finset (Fin D.g)) : Set (Space d) := ⋃ i ∈ s, (D.G i).carrier

theorem unique :
    ∀ᵐ x ∂volume, ∀ i s j t,
      signed s x ∈ (Sum.elim D.Q D.G i).carrier →
      signed t x ∈ (Sum.elim D.Q D.G j).carrier → i = j ∧ s = t :=
  GraphRun.unique _ D.separate D.reflected

theorem separate (s : Finset (Fin D.g)) (i) (hi : i ∉ s) :
    Construction.Separated (D.G i).carrier (tiles D s) := by
  filter_upwards [unique D] with x hx u v hu hv
  obtain ⟨j,hj,hv'⟩ := Set.mem_iUnion₂.mp hv
  have he := (hx (.inr i) u (.inr j) v hu hv').1
  exact hi ((Sum.inr.inj he).symm ▸ hj)

theorem separateQ (s : Finset (Fin D.g)) :
    Construction.Separated (⋃ i, (D.Q i).carrier) (tiles D s) := by
  filter_upwards [unique D] with x hx u v hu hv
  obtain ⟨i,hu'⟩ := Set.mem_iUnion.mp hu
  obtain ⟨j,_,hv'⟩ := Set.mem_iUnion₂.mp hv
  exact Sum.inl_ne_inr (hx (.inl i) u (.inr j) v hu' hv').1

end Family

end RieszBases.Construction.GraphRun
