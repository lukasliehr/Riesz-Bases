module

public import RieszBases.Necessity.Suspension.Stationary
public import RieszBases.Necessity.Suspension.Joint

@[expose] public section

/-!
# The bound for the full joint spectral projection
-/

open MeasureTheory Set Filter Topology UnitAddTorus

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- Only the centered mode intersects the translated body. -/
theorem small_shift {K : Set (E^(n+2))} (hsmall : ∀ x ∈ K, ∀ i, |x i| < 1 / 32)
    {a r : ℝ} (ha : |a| < 1 / 16) (hr : |r| < 1 / 16) (t : E^n) :
    Small {x | consE a (consE r t) + x ∈ interior K} := by
  intro x hx
  have h₀ := hsmall _ (interior_subset hx) 0
  have h₁ := hsmall _ (interior_subset hx) (Fin.succ 0)
  simp only [abs_lt, PiLp.add_apply, consE_apply_zero, consE_apply_succ] at h₀ h₁ ha hr ⊢
  constructor <;> constructor <;> linarith

def Data.FullGood (D : Data n) (K : Set (E^(n+2))) (a r : ℝ) : Prop :=
  ‖spec D.R {x | consE a (consE r D.t) + x ∈ interior K} - D.M‖ ≤ gap D.γ

theorem Data.Good.full {D : Data n} {K : Set (E^(n+2))} {a r : ℝ}
    (h : D.Good K a r) (hsmall : ∀ x ∈ K, ∀ i, |x i| < 1 / 32)
    (ha : |a| < 1 / 16) (hr : |r| < 1 / 16) : D.FullGood K a r := by
  let B := {x | consE a (consE r D.t) + x ∈ interior K}
  have hs : Small B := small_shift (n := n) (K := K) hsmall ha hr D.t
  have he : spec D.R B = D.proj B :=
    spec_small (H := D.H) (n := n) (B := B) D.R hs
  exact Eq.mpr (congrArg (fun A : D.G →L[ℂ] D.G => ‖A - D.M‖ ≤ gap D.γ) he) h

/-- The stationary data of `exists_stationary`, for the full joint spectrum. -/
theorem exists_stationary_joint {K Λ : Set (E^(n+2))} (hK : Convex ℝ K)
    (hsmall : ∀ x ∈ K, ∀ i, |x i| < 1 / 32)
    (h : IsRieszBasisOfExponentials K Λ)
    (hZ : ∀ ξ ∈ Λ, ∀ i, ∃ m : ℤ, ξ i = m) :
    ∃ D : Data n, ∀ᵐ r : ℝ, ∀ᵐ a : ℝ, |a| < 1 / 16 → |r| < 1 / 16 → D.FullGood K a r := by
  refine Exists.imp (fun D hD => ?_) (exists_stationary hK hsmall h hZ)
  filter_upwards [hD] with r hr'
  filter_upwards [hr'] with a ha' ha hr
  exact Data.Good.full (ha' ha hr) hsmall ha hr

/-- Transfer a strong limit of zero-mode projections with a common comparison
bound. This form only requires pointwise convergence on the lattice torus. -/
theorem Data.bound_of_limit (D : Data n)
    {B : ℕ → Set (E^(n+2))} {C : Set (E^(n+2))}
    (hB : ∀ j, MeasurableSet (B j)) (hC : MeasurableSet C)
    (he : ∀ θ, ∀ᶠ j in atTop, (tLift (n+2) θ ∈ B j ↔ tLift (n+2) θ ∈ C))
    (hb : ∀ j, ‖D.proj (B j) - D.M‖ ≤ gap D.γ) :
    ‖D.proj C - D.M‖ ≤ gap D.γ := by
  refine norm_sub_le_of_tendsto (T := fun j => D.proj (B j)) (S := fun _ => D.M)
    (Real.sqrt_nonneg _) ?_ (fun _ => tendsto_const_nhds) hb
  intro x
  exact (mode D.R 0).continuous.continuousAt.tendsto.comp
    (D.R.tendsto_spec (fun i => measurableEmbedding_tLift.measurable (hB i))
      (measurableEmbedding_tLift.measurable hC) he
        (ContinuousLinearMap.adjoint (mode D.R 0).toContinuousLinearMap x))

end RieszBases.Suspension
