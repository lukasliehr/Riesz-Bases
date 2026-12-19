module

public import RieszBases.Sufficiency.Geometry.Windows
public import RieszBases.Sufficiency.Geometry.Orbits
public import RieszBases.Sufficiency.Geometry.BoxCharge

@[expose] public section

/-!
# Box data for Proposition 6.2

The displacement travels with each closed box. Reflection is accounted
for in the definition of `changeCost`; only one of each reflected pair
is stored.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)}

/-- A nondegenerate closed box equipped with a displacement. -/
structure Tile (d : ℕ) where
  lo : Fin d → ℝ
  hi : Fin d → ℝ
  lt : ∀ i, lo i < hi i
  delta : Space d

namespace Tile

def carrier (T : Tile d) : Set (Space d) := box T.lo T.hi

def cost (P : Set (Space d)) (N : ℕ) (T : Tile d) : Counts N d :=
  changeCost N T.delta (P ∩ T.carrier)

def size (T : Tile d) := Metric.diam T.carrier ^ (d-1)

def Hits (B : Normal P) (T : Tile d) : Prop :=
  ∃ n ∈ B.D, Oblique n ∧ (T.carrier ∩ wall P n).Nonempty

/-- The later tile can be placed inside the earlier one. -/
def Nests (P : Set (Space d)) (T U : Tile d) : Prop :=
  ∃ v, move v U.carrier ⊆ T.carrier ∧ move v (P ∩ U.carrier) ⊆ interior P

/-- A graph over the complement of the coordinate `k`. The two strict
face tests are independent of the sign of the vertical normal. -/
structure Graph (B : Normal P) (T : Tile d) where
  normal : Space d
  mem : normal ∈ B.D
  oblique : Oblique normal
  k : Fin d
  nz : normal k ≠ 0
  strict : ∀ x ∈ T.carrier, ∀ n ∈ B.D, n ≠ normal → ⟪n,x⟫ < 1
  crosses : ∀ x ∈ T.carrier, ∃ t ∈ Ioo (T.lo k) (T.hi k),
    ⟪normal, x + (t - x k) • dir k⟫ = 1

structure RationalGraph (B : Normal P) (T : Tile d) extends Graph B T where
  width_rat : ∀ i, i ≠ k → ∃ q : ℚ, T.hi i - T.lo i = q
  shift_rat : ∀ i, i ≠ k → ∃ q : ℚ, T.delta i = q

end Tile

/-- The closed-box family of Lemma 6.1 after dropping null pieces. -/
structure Families (P : Set (Space d)) where
  n : ℕ
  tile : Fin n → Tile d
  inside : ∀ i, (interior (P ∩ (tile i).carrier)).Nonempty
  separate : ∀ i j, i ≠ j →
    Disjoint (interior (tile i).carrier) (interior (tile j).carrier)
  reflected : ∀ i j, Disjoint (interior (tile i).carrier) (interior (-(tile j).carrier))
  cover : ∀ x ∈ P, ∃ i, x ∈ (tile i).carrier ∨ -x ∈ (tile i).carrier
  cost : ∀ N, 0 < N → charge N P + ∑ i, (tile i).cost P N = 0

/-- The output of Proposition 6.2 before enlargement. -/
structure Decomposition (B : Normal P) (δ : ℝ) where
  q : ℕ
  g : ℕ
  Q : Fin q → Tile d
  G : Fin g → Tile d
  pos : 0 < q
  budget : ∑ i, (Q i).size < δ
  inside : ∀ i, (interior (P ∩ (Q i).carrier)).Nonempty
  hits : ∀ i, (Q i).Hits B
  nested : ∀ i j : Fin q, i.val + 1 = j.val → (Q i).Nests P (Q j)
  graph : ∀ j, (G j).RationalGraph B
  separate : ∀ i j : Fin q ⊕ Fin g, i ≠ j →
    Disjoint (interior (Sum.elim Q G i).carrier) (interior (Sum.elim Q G j).carrier)
  reflected : ∀ i j : Fin q ⊕ Fin g,
    Disjoint (interior (Sum.elim Q G i).carrier) (interior (-(Sum.elim Q G j).carrier))
  cost : ∀ N, 0 < N →
    charge N P + ∑ i, (Q i).cost P N + ∑ j, (G j).cost P N = 0

end RieszBases.Construction.Subdivision
