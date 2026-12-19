module

public import RieszBases.Necessity.Ridge.Concrete
public import RieszBases.Necessity.Cutoff.Transverse

@[expose] public section

/-!
# The two-direction ridge construction

The commuting algebra and the transverse estimate supply the only remaining
input to the normalized construction.
-/

open MeasureTheory Set

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

theorem hasTransverse (n : ℕ) : HasTransverse n :=
  hasTransverse_of_small fun D v w a b hind _ hT => D.small_transverse v w a b hind hT

/-- Stationary ridge data for any full-dimensional top section. -/
theorem exists_ridge_data {n : ℕ} (C : Set (E^(n+2))) (hp : IsPolytope C)
    (hi : (interior C).Nonempty) (hs : IsCentrallySymmetric C)
    (hb : AdmitsRieszBasisOfExponentials C) :
    let S := sec C (topE C)
    (interior S).Nonempty → ∀ u, ‖u‖ = 1 → Nonempty (RidgeData S u) :=
  exists_ridge_data_of_transverse (hasTransverse n) C hp hi hs hb

end RieszBases.Ridge
