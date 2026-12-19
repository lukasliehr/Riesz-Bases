module

public import RieszBases.Sufficiency.Subdivision.Mesh

@[expose] public section

/-!
# Rational displacement and the remaining small tiles
-/
open Set MeasureTheory Filter
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section
namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)}

/-- Rearrangement of a single graph box. The first list member can
be made small enough to nest in a preceding box. -/
structure GraphSplit (B : Normal P) (T : Tile d) (δ ε : ℝ) where
  n : ℕ
  R : Tile d
  Q : Fin n → Tile d
  pos : 0 < n
  graph : R.RationalGraph B
  sub : R.carrier ⊆ T.carrier
  within : ∀ i, (Q i).carrier ⊆ T.carrier
  small : ∀ i, Metric.diam (Q i).carrier < ε
  budget : ∑ i, (Q i).size < δ
  inside : ∀ i, (interior (P ∩ (Q i).carrier)).Nonempty
  hits : ∀ i, (Q i).Hits B
  nested : ∀ i j : Fin n, i.val + 1 = j.val → (Q i).Nests P (Q j)
  separate : ∀ i j : Fin n, i ≠ j →
    Disjoint (interior (Q i).carrier) (interior (Q j).carrier)
  apart : ∀ i, Disjoint (interior (Q i).carrier) (interior R.carrier)
  cost : ∀ N, 0 < N → T.cost P N = R.cost P N + ∑ i, (Q i).cost P N

end RieszBases.Construction.Subdivision
