module

public import RieszBases.Sufficiency.Subdivision.Tile
public import RieszBases.Sufficiency.Geometry.RunPlan

@[expose] public section

/-!
# Interface for the first block of the construction

The last translation sets the initial class of the following reset.
The radius of the retained ball and the lower bound on testing radii
are fixed before the enlargement width and lattice denominator.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision.Decomposition

open Criterion Relations Cuts

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {ρ η : ℝ} (D : Decomposition B ρ)

def qDiam (i : Fin D.q) : ℝ := Metric.diam (D.Q i).carrier

def qLast : Fin D.q := ⟨D.q - 1, by have := D.pos; omega⟩

def qCount := D.q * (2*d*B.D.card)

def qBudget (b : ℝ) : ℝ :=
  (↑(2*d*B.D.card : ℕ) : ℝ) * 4^(d-1) * (b^(d-1) + 2*ρ)

def QRun (C : Centers B η) (a b : ℝ) : Prop :=
  ∃ r > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop,
    ∀ K ≥ K₀, ∀ δ' ≤ δ, ∃ (U : Set (Space d)) (t : Space d),
      Metric.ball 0 r ⊆ U ∧ U ⊆ cube0 d (2 * D.qDiam D.qLast) ∧
      ‖t‖ ≤ D.qDiam D.qLast ∧
      Run C a δ' ε K N (cube0 d b) U (⋃ i, (D.Q i).carrier)
        D.qCount (qBudget (B := B) (ρ := ρ) b)
        ((∑ i, (D.Q i).cost P N) - tcharge N t U)

end RieszBases.Construction.Subdivision.Decomposition
