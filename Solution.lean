module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import RieszBases

@[expose] public section

open MeasureTheory Submodule
open scoped InnerProductSpace Real

noncomputable section

local notation "ℝ^" d => EuclideanSpace ℝ (Fin d)

-- Complex L² with respect to Lebesgue measure restricted to K.
local notation "L²(" K ")" => Lp ℂ 2 (volume.restrict K)

variable {d : ℕ}

/-! ## Riesz bases of exponentials -/

/-- The exponential of frequency ξ, where ⟪ξ, x⟫ is the Euclidean dot product. -/
def e (ξ x : ℝ^d) : ℂ :=
  Complex.exp (2 * π * Complex.I * ⟪ξ, x⟫_ℝ)

section

variable {K : Set (ℝ^d)} {ι : Type*} (E : ι → L²(K))

/-- The complex linear span of the family E is dense in L²(K). -/
def IsCompleteSystem : Prop :=
  Dense (span ℂ {E i | i : ι} : Set L²(K))

/-- The same bounds α and β work for every finite linear combination. -/
def HasRieszBounds : Prop :=
  ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧
    ∀ (S : Finset ι) (c : ι → ℂ),
      α * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ S, c i • E i‖ ^ 2 ∧
      ‖∑ i ∈ S, c i • E i‖ ^ 2 ≤ β * ∑ i ∈ S, ‖c i‖ ^ 2

/-- A Riesz basis is a complete family satisfying the two Riesz bounds. -/
def IsRieszBasis : Prop :=
  IsCompleteSystem E ∧ HasRieszBounds E

end

/-- The exponentials with frequencies in Λ form a Riesz basis for L²(K).
The notation `=ᵐ[volume.restrict K]` means equality almost everywhere on K. -/
def IsRieszBasisOfExponentials (K Λ : Set (ℝ^d)) : Prop :=
  Λ.Countable ∧
    ∃ E : Λ → L²(K),
      (∀ ξ : Λ, E ξ =ᵐ[volume.restrict K] e ξ) ∧ IsRieszBasis E

/-- Some countable set of frequencies gives a Riesz basis for L²(K). -/
def AdmitsRieszBasisOfExponentials (K : Set (ℝ^d)) : Prop :=
  ∃ Λ, IsRieszBasisOfExponentials K Λ

/-! ## Polytopes and their facets -/

/-- A polytope is the convex hull of finitely many points. -/
def IsPolytope (P : Set (ℝ^d)) : Prop :=
  ∃ V : Finset (ℝ^d), P = convexHull ℝ V

/-- Reflection about some center c preserves S. -/
def IsCentrallySymmetric (S : Set (ℝ^d)) : Prop :=
  ∃ c : ℝ^d, ∀ x ∈ S, 2 • c - x ∈ S

/-- The dimension of a nonempty set is the dimension of its affine hull. -/
def affineDimension (F : Set (ℝ^d)) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ F).direction

/-- A facet is a face of dimension d − 1. Every nonempty face of a polytope P
is exposed, so it consists of all maximizers of some linear functional on P. -/
def IsFacet (P F : Set (ℝ^d)) : Prop :=
  F.Nonempty ∧ IsExposed ℝ P F ∧ affineDimension F = d - 1

/-- Each facet may have its own center of symmetry. -/
def HasCentrallySymmetricFacets (P : Set (ℝ^d)) : Prop :=
  ∀ F, IsFacet P F → IsCentrallySymmetric F

/-! ## The characterization -/

/-- A convex set of positive measure admits a Riesz basis of
exponentials exactly when its closure is a centrally symmetric polytope
whose facets are centrally symmetric. -/
theorem MainResult (d : ℕ) (hd : 1 ≤ d) (K : Set (ℝ^d))
    (hK : Convex ℝ K) (hvol : 0 < volume K) :
    AdmitsRieszBasisOfExponentials K ↔
      IsPolytope (closure K) ∧
      IsCentrallySymmetric (closure K) ∧
      HasCentrallySymmetricFacets (closure K) := by
  exact RieszBases.mainResult d hd K hK hvol

#print axioms MainResult
