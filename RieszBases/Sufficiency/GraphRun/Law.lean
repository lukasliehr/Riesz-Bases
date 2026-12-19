module

public import RieszBases.Sufficiency.GraphRun.Separate

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.GraphRun

open Criterion Relations Cuts Subdivision

variable {d n N K : ℕ} {a b c δ ε η r L : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {T : Tile d}

/-! The second block starts with an arbitrary bounded remainder
containing a fixed ball. Its first reset uses the incoming translation.
All further resets together can be made arbitrarily cheap. -/

variable {ρ R : ℝ} (D : Decomposition B ρ)

def GRun (C : Centers B η) (a c r R : ℝ) (s : Finset (Fin D.g)) : Prop :=
  ∃ δ > 0, ∃ k : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ᶠ N : ℕ in atTop, m ∣ N →
    ∀ K : ℕ, ∀ δ' ≤ δ, ∀ ε ≥ 0, ∀ U : Set (Space d), ∀ t : Space d,
      Metric.ball 0 r ⊆ U → U ⊆ cube0 d R →
      ∃ V, BoxStep V ∧ Run C a δ' ε K N U V (⋃ i ∈ s, (D.G i).carrier)
        k ((2*d : ℕ) * R^(d-1) + c)
        ((∑ i ∈ s, (D.G i).cost P N) + tcharge N t U)

end RieszBases.Construction.GraphRun
