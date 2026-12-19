module

public import RieszBases.Necessity.FacetReduction
public import RieszBases.Toolkit.ExchangeDefects

@[expose] public section

/-!
# Single-phase comparison in Proposition 11.3

We can work without ergodicity. Choose the first corner as base point. The
other three displacements are v, w and v+w. Multiplying eigenfunctions shows
that their supports satisfy A ∩ B ⊆ D modulo null sets. The union bound then
gives the direction of the inequality needed for Minkowski uniqueness.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RieszBases
open Cancellation

local notation:max "E^" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

theorem faceArea_ne_top_of_compact {S : Set (E^(n+1))} (hc : IsCompact S) (u : E^(n+1)) :
    faceArea S u ≠ ⊤ := by
  have he : IsExposed ℝ S (face S u) := fun _ => ⟨InnerProductSpace.toDual ℝ _ u, rfl⟩
  exact (((he.isCompact hc).image (rotTo u).continuous).image continuous_tailE).measure_lt_top.ne

/-- Operator and support data needed from the four one-sided limits.
U and V are the two exchanges of Lemma 11.2. The four endpoint columns
have initial spaces in the invariant corner. -/
structure RidgeData (S : Set (E^(n+1))) (u : E^(n+1)) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  Ω : H
  M : StarSubalgebra ℂ (H →L[ℂ] H)
  e : H →L[ℂ] H
  Q : H →L[ℂ] H
  U : H →L[ℂ] H
  V : H →L[ℂ] H
  B₁ : H →L[ℂ] H
  B₂ : H →L[ℂ] H
  B₃ : H →L[ℂ] H
  B₄ : H →L[ℂ] H
  corner : Corner M Ω e
  proj : IsStarProjection Q
  plus : Side M e Q U V B₂ B₃
  minus : Side M e Q V U B₁ B₄
  small : Small M Ω (U - V)
  Y : Type
  [meas : MeasurableSpace Y]
  μ : Measure Y
  [prob : IsProbabilityMeasure μ]
  A : Set Y
  B : Set Y
  D : Set Y
  measurableB : MeasurableSet B
  overlap : A ∩ B ⊆ D
  scale : ℝ
  pos : 0 < scale
  R₀ : ‖B₁ Ω‖ ^ 2 = scale * (faceArea S u).toReal
  R₁ : ‖B₄ Ω‖ ^ 2 = scale * μ.real D * (faceArea S u).toReal
  L₀ : ‖B₂ Ω‖ ^ 2 = scale * μ.real A * (faceArea S (-u)).toReal
  L₁ : ‖B₃ Ω‖ ^ 2 = scale * μ.real B * (faceArea S (-u)).toReal

attribute [local instance] RidgeData.normed RidgeData.inner RidgeData.complete
  RidgeData.meas RidgeData.prob

/-- Comparing one phase suffices, even if not all eigenfunctions have full support. -/
theorem RidgeData.le {S : Set (E^(n+1))} {u : E^(n+1)} (d : RidgeData S u)
    (hc : IsCompact S) : faceArea S u ≤ faceArea S (-u) := by
  have h := d.corner.balance d.plus d.minus d.proj d.small
  rw [d.R₁, d.R₀, d.L₁, d.L₀] at h
  have hw : d.μ.real d.A + d.μ.real d.B ≤ 1 + d.μ.real d.D := by
    rw [← measureReal_union_add_inter d.measurableB]
    exact add_le_add measureReal_le_one (measureReal_mono d.overlap)
  have hc' : 0 < d.scale * (1 + d.μ.real d.D) :=
    mul_pos d.pos (add_pos_of_pos_of_nonneg one_pos measureReal_nonneg)
  apply (ENNReal.toReal_le_toReal (faceArea_ne_top_of_compact hc _)
    (faceArea_ne_top_of_compact hc _)).mp
  apply le_of_mul_le_mul_left _ hc'
  calc
    _ = d.scale * (d.μ.real d.A + d.μ.real d.B) * (faceArea S (-u)).toReal := by
      linear_combination h
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw d.pos.le)
      ENNReal.toReal_nonneg

/-- Geometric conclusion of the four-limit argument. The remaining construction
needs to be made only in the two distinguished normal directions. -/
theorem facets_of_ridge_data (hn : 1 ≤ n) {K : Set (E^(n+2))}
    (hp : IsPolytope K) (hint : (interior K).Nonempty)
    (hs : IsCentrallySymmetric K) (hb : AdmitsRieszBasisOfExponentials K)
    (hdata : ∀ C : Set (E^(n+2)), IsPolytope C → (interior C).Nonempty →
      IsCentrallySymmetric C → AdmitsRieszBasisOfExponentials C →
      let S := sec C (topE C)
      (interior S).Nonempty → ∀ u, ‖u‖ = 1 → Nonempty (RidgeData S u)) :
    ∀ F, IsFacet K F → IsCentrallySymmetric F := by
  refine facets_of_top_ridge_le hn hp hint ?_
  intro O
  let C := O '' K
  have hc : IsConvexBody C := IsConvexBody.image_isometry ⟨hp.isCompact, hp.convex, hint⟩ O
  dsimp only
  intro hi u hu
  obtain ⟨d⟩ := hdata C (hp.image_linear O.toLinearEquiv.toLinearMap) hc.2.2
    (hs.image_linear O.toLinearEquiv.toLinearMap) (admits_image_isometry O hb) hi u hu
  exact d.le (hc.sec_isCompact _)

end RieszBases
