module

public import Mathlib

@[expose] public section

/-!
# The output of Proposition 7.1 (stationary projections) for `k = d`

`StationaryData Ω` packages what Section 8 of the paper uses from Proposition 7.1 (with `k = d`),
for an open set `Ω ⊆ ℝ^d`:

* a complex Hilbert space `H` (in the paper, `L²(Y, μ)` for the hull `Y` of the frequency set);
* the spectral projections `proj S = 𝟙_S(𝐃)` of the translation action of `ℝ^d` on `H`, for Borel
  sets `S`; they are orthogonal projections, monotone in `S`, and converge strongly when the
  indicator functions converge pointwise (dominated convergence for spectral integrals);
* the constant function `one ≠ 0`, which is invariant, so that `proj S one = 𝟙_S(0) • one`
  (`proj_one_of_mem`, `proj_one_of_notMem`);
* a norm-continuous family `M` of orthogonal projections, an open set `U ⊇ closure Ω` and `γ < 1`
  with `‖𝟙_Ω(z + 𝐃) - M z‖ ≤ γ` for almost every `z ∈ U`, where
  `𝟙_Ω(z + 𝐃) = proj {ξ | z + ξ ∈ Ω}`.

The existence of these data for `Ω = interior K`, when `K` admits a Riesz basis of exponentials
(after normalizing `K` to be small with integer frequencies), is proved in
`RieszBases/Necessity/Stationary.lean`, from the fiber estimate for the group `ℤ^d` (Proposition 7.1
of the paper in the case of the lattice) and the spectral theorem for unitary representations of
`ℤ^d`. Only `z ∈ U` is needed in Section 8: the points `z` used there are close to `closure Ω`.
-/

open MeasureTheory Filter Topology

namespace RieszBases

/-- The output of Proposition 7.1 of the paper for `k = d`, in the form used in Section 8. -/
structure StationaryData {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- The Hilbert space (`L²(Y, μ)` in the paper). -/
  H : Type
  [instNormedAddCommGroup : NormedAddCommGroup H]
  [instInnerProductSpace : InnerProductSpace ℂ H]
  [instCompleteSpace : CompleteSpace H]
  /-- The spectral projections `𝟙_S(𝐃)`. -/
  proj : Set (EuclideanSpace ℝ (Fin d)) → H →L[ℂ] H
  isStarProjection_proj : ∀ S, MeasurableSet S → IsStarProjection (proj S)
  proj_mul_proj : ∀ S T, MeasurableSet S → MeasurableSet T → S ⊆ T → proj S * proj T = proj S
  tendsto_proj : ∀ (S : ℕ → Set (EuclideanSpace ℝ (Fin d))) (T : Set (EuclideanSpace ℝ (Fin d))),
    (∀ n, MeasurableSet (S n)) → MeasurableSet T → (∀ ξ, ∀ᶠ n in atTop, (ξ ∈ S n ↔ ξ ∈ T)) →
    ∀ y, Tendsto (fun n => proj (S n) y) atTop (𝓝 (proj T y))
  /-- The constant function, which is invariant under the action. -/
  one : H
  one_ne_zero : one ≠ 0
  proj_one_of_mem : ∀ S, MeasurableSet S → (0 : EuclideanSpace ℝ (Fin d)) ∈ S → proj S one = one
  proj_one_of_notMem : ∀ S, MeasurableSet S → (0 : EuclideanSpace ℝ (Fin d)) ∉ S → proj S one = 0
  /-- The stationary projections `M_z`. -/
  M : EuclideanSpace ℝ (Fin d) → H →L[ℂ] H
  continuous_M : Continuous M
  isStarProjection_M : ∀ z, IsStarProjection (M z)
  γ : ℝ
  γ_lt_one : γ < 1
  /-- An open neighbourhood of `closure Ω` on which the comparison estimate holds. -/
  U : Set (EuclideanSpace ℝ (Fin d))
  isOpen_U : IsOpen U
  closure_subset_U : closure Ω ⊆ U
  norm_sub_le : ∀ᵐ z, z ∈ U → ‖proj {ξ | z + ξ ∈ Ω} - M z‖ ≤ γ

attribute [instance] StationaryData.instNormedAddCommGroup StationaryData.instInnerProductSpace
  StationaryData.instCompleteSpace

end RieszBases
