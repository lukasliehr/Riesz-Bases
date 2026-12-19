module

public import RieszBases.Sufficiency.Geometry.Centers
public import RieszBases.Sufficiency.Criterion.Steps

@[expose] public section

/-!
# Coordinate cuts with prescribed remainders

A Boolean sign `true` is the positive orientation in that coordinate.
The apex coordinate along the normal is ignored.
-/
open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d J : ℕ} {a b η ε : ℝ} {P : Set (Space d)} {B : Normal P}

structure Cut (d : ℕ) where
  axis : Fin d
  orient : Fin d → Bool
  β : ℝ
  ω : ℝ
  apices : Finset (Space d)

namespace Cut
variable (c : Cut d)

def quadrant (x y : Space d) : Prop :=
  ∀ i, i ≠ c.axis → signed (c.orient i) (x i) ≤ y i

def raised (x : Space d) := ∃ y ∈ c.apices, c.quadrant x y

open scoped Classical in
def accepts (x : Space d) : Prop :=
  signed (c.orient c.axis) (x c.axis) ≤ c.β + if c.raised x then c.ω else 0

def region : Set (Space d) := {x | c.accepts x}

end Cut

structure Plan (d J : ℕ) where
  U : Fin (J+1) → Set (Space d)
  W : Fin J → Set (Space d)
  t : Fin J → Space d
  tests : Fin J → Finset (Cut d)
  check : Fin J → Prop

def BoxStep (S : Set (Space d)) : Prop :=
  Bornology.IsBounded S ∧ ∃ T, S =ᵐ[volume] T ∧ Folding.Rectangular T

namespace Plan
variable (L : Plan d J)

def V (j : Fin J) := {x ∈ L.W j | ∀ c ∈ L.tests j, c.accepts x}

def layer (j : Fin J) := L.U j.castSucc \ L.U j.succ

def exterior (P : Set (Space d)) (j : Fin J) (s : Bool) :=
  {z : Space d | L.check j ∧ signed s z ∈ L.V j \ P}

/-- Geometric input. The windows need no regularity or interior
assumption, and disjointness is only required up to null sets. -/
structure Valid (C : Centers B η) (a b : ℝ) : Prop where
  start : L.U 0 = cube0 d b
  finish : BoxStep (L.U (Fin.last J))
  measurable : ∀ j, MeasurableSet (L.U j)
  window : ∀ j : Fin J, ∀ x ∈ L.U j.castSucc, x + L.t j ∈ L.W j
  update : ∀ j : Fin J, ∀ x, x ∈ L.U j.succ ↔ x ∈ L.U j.castSucc ∧
    x + L.t j ∈ L.V j ∧ (L.check j → x + L.t j ∈ P)
  away : ∀ j, L.check j → L.W j ⊆ C.away ∩ thicken P (5*a)
  separate : ∀ᵐ z ∂volume, ∀ j s k t,
    z ∈ L.exterior P j s → z ∈ L.exterior P k t → j = k ∧ s = t

/-- Only windows on which tests occur contribute to the budget. -/
def cost (R : Fin J → ℝ) :=
  ∑ j : Fin J, ((L.tests j).card : ℝ) * (R j) ^ (d-1)

structure Budget (R : Fin J → ℝ) (c δ ε : ℝ) (K : ℕ) : Prop where
  total : L.cost R ≤ c
  size : ∑ j, (L.tests j).card ≤ K
  radius : ∀ j, (L.tests j).Nonempty → δ ≤ R j
  near : ∀ j, (L.tests j).Nonempty → ∃ p, ∀ z ∈ L.W j, Near (R j) z p
  feasible : ∀ j, (L.tests j).Nonempty → (L.V j).Nonempty
  width : ∀ j, ∀ t ∈ L.tests j, 0 ≤ t.ω ∧ t.ω ≤ ε
  quadrants : ∀ j, ∀ t ∈ L.tests j, t.apices.card ≤ K

/-- The extra introductory and final layers carry zero charge for
every functional vanishing on bounded rectangular step sets. -/
def Realized {Z : Set (Space d)} (H : Patch N P (cube0 d a) Z) : Prop :=
  ∃ (n : ℕ) (R : Steps d n), R.Admissible H ∧
    ∀ {G : Type} [AddCommMonoid G] (f : Space d → Set (Space d) → G),
      (∀ t S, BoxStep S → f t S = 0) →
      ∑ i, f (R.t i) (R.layer i) = ∑ j, f (L.t j) (L.layer j)

end Plan

open scoped Topology in
def RealizationLaw (C : Centers B η) : Prop :=
  ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ c : ℝ, 0 < c ∧
    ∀ δ : ℝ, 0 < δ → ∀ K : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ N : ℕ, 0 < N → 1 / (N : ℝ) ≤ τ →
      ∀ b : ℝ, 0 < b → b ≤ a/2 →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ τ →
      ∀ (J : ℕ) (L : Plan d J) (R : Fin J → ℝ)
        (H : Patch N P (cube0 d a) (C.enlarged a)),
        L.Valid C a b → L.Budget R c δ ε K → L.Realized H

end RieszBases.Cuts
