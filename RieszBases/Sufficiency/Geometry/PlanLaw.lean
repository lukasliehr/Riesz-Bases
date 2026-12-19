module

public import RieszBases.Sufficiency.Geometry.Height

@[expose] public section

/-!
# Interface between the constructions of §§5 and 6

`Plans` leaves the choice of a small cut width and a sufficiently fine
mesh until after all size, multiplicity and complexity budgets have been
fixed. This is the order in which the site construction needs the data.
-/

open Filter Topology
noncomputable section

namespace RieszBases.Construction

open Criterion Cuts

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {η : ℝ}

/-- One input to the coordinate-cut realization theorem, with the
periodic counting identity in the quotient by rectangular step functions. -/
def HasPlan (C : Centers B η) (a c δ : ℝ) (K : ℕ) (τ : ℝ) (k : ℕ) : Prop :=
  ∃ (N : ℕ), 0 < N ∧ k ∣ N ∧ 1 / (N : ℝ) ≤ τ ∧
  ∃ (b ε : ℝ), 0 < b ∧ b ≤ a/2 ∧ 0 ≤ ε ∧ ε ≤ τ ∧
  ∃ (J : ℕ) (L : Plan d J) (R : Fin J → ℝ), L.Valid C a b ∧ L.Budget R c δ ε K ∧
    charge N P + ∑ j, tcharge N (L.t j) (L.layer j) = 0

def Plans (C : Centers B η) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ c : ℝ, 0 < c →
    ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ ∀ τ : ℝ, 0 < τ → ∀ k : ℕ, 0 < k → HasPlan C a c δ K τ k

theorem programs_of_plans {C : Centers B η} (realize : RealizationLaw C) (plan : Plans C) :
    Programs B C := by
  filter_upwards [realize,self_mem_nhdsWithin] with a ha hp
  obtain ⟨c,hc,huse⟩ := ha
  obtain ⟨δ,K,hδ,hplan⟩ := plan a hp c hc
  obtain ⟨τ,hτ,run⟩ := huse δ hδ K
  intro k hk
  obtain ⟨N,hN,hk',hm,b,ε,hb,hb',hε,hε',J,L,R,hv,ht,hcount⟩ := hplan τ hτ k hk
  refine ⟨N,hN,hk',fun H => ?_⟩
  exact rectangular_of_realized hN H L (run N hN hm b hb hb' ε hε hε' J L R H hv ht) hcount

end RieszBases.Construction
