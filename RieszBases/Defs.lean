module

public import Mathlib

@[expose] public section

/-!
# Definitions

The definitions used throughout the proof are in the namespace `RieszBases`.
The reader-facing formulation in `Solution.lean` unpacks the
Riesz inequalities, completeness and facet condition into named predicates.
Lean checks that the two formulations agree by definition.
-/

open MeasureTheory Set Submodule
open scoped InnerProductSpace

namespace RieszBases

/-- The exponential `e_ξ(x) = exp(2πi ⟪ξ, x⟫)`. -/
noncomputable def e {d : ℕ} (ξ x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ⟪ξ, x⟫_ℝ)

/-- `{e_ξ}_{ξ ∈ Λ}` is a Riesz basis of exponentials for `L²(K)`. -/
def IsRieszBasisOfExponentials {d : ℕ} (K Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Λ.Countable ∧
  ∃ E : Λ → Lp ℂ 2 (volume.restrict K),
    (∀ ξ, E ξ =ᵐ[volume.restrict K] e ξ) ∧
    Dense (span ℂ {E ξ | ξ : Λ} : Set (Lp ℂ 2 (volume.restrict K))) ∧
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ (S : Finset Λ) (c : Λ → ℂ),
      α * ∑ ξ ∈ S, ‖c ξ‖ ^ 2 ≤ ‖∑ ξ ∈ S, c ξ • E ξ‖ ^ 2 ∧
      ‖∑ ξ ∈ S, c ξ • E ξ‖ ^ 2 ≤ β * ∑ ξ ∈ S, ‖c ξ‖ ^ 2

/-- `K` admits a Riesz basis of exponentials. -/
def AdmitsRieszBasisOfExponentials {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ Λ : Set (EuclideanSpace ℝ (Fin d)), IsRieszBasisOfExponentials K Λ

/-- A polytope is the convex hull of finitely many points. -/
def IsPolytope {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ V : Finset (EuclideanSpace ℝ (Fin d)), P = convexHull ℝ V

/-- `A` is centrally symmetric. -/
def IsCentrallySymmetric {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin d), ∀ x ∈ A, 2 • c - x ∈ A

/-- A facet: an exposed face of dimension `d - 1`. -/
def IsFacet {d : ℕ} (P F : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  F.Nonempty ∧ IsExposed ℝ P F ∧ Module.finrank ℝ (affineSpan ℝ F).direction = d - 1

end RieszBases
