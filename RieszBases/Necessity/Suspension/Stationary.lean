module

public import RieszBases.Necessity.Suspension.Mode
public import RieszBases.Necessity.TwistedTest

@[expose] public section

/-!
# Stationary projection bound for a normalized ridge

The tail translation can be fixed by Fubini before taking any limits in
the two leading coordinates. All relevant sets are in one fundamental
domain in these coordinates, so the projection lives in the zero mode.
-/

open MeasureTheory Set Filter Topology UnitAddTorus Metric

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ}

theorem exists_good_tail_two {P : (T^(n+2)) → Prop} (h : ∀ᵐ s, P s) :
    ∃ t : E^n, ‖t‖ < 1 / 8 ∧ ∀ᵐ r : ℝ, ∀ᵐ a : ℝ,
      consE a (consE r t) ∈ cCube (n+2) → P (tProj (consE a (consE r t))) := by
  have ha := measurePreserving_consE.quasiMeasurePreserving.ae (ae_tProj_of_ae h)
  have ha' := (Measure.measurePreserving_swap (μ := (volume : Measure (E^(n+1))))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae ha
  have hr := measurePreserving_consE.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod ha')
  have hr' := (Measure.measurePreserving_swap (μ := (volume : Measure (E^n)))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hr
  have ht := Measure.ae_ae_of_ae_prod hr'
  have hne : volume (Metric.ball (0 : E^n) (1 / 8)) ≠ 0 :=
    (measure_ball_pos volume (0 : E^n) (by norm_num)).ne'
  have := ae_restrict_neBot.2 hne
  obtain ⟨t, h₁, h₂⟩ :=
    ((ae_restrict_of_ae (s := Metric.ball (0 : E^n) (1 / 8)) ht).and
      (ae_restrict_mem (μ := volume) measurableSet_ball)).exists
  exact ⟨t, by simpa using h₂, h₁⟩

theorem small_front_of_mem {Ω : Set (E^(n+2))} (hsmall : ∀ x ∈ Ω, ∀ i, |x i| < 1 / 32)
    {t : E^n} {a r : ℝ} (ha : |a| < 1 / 16) (hr : |r| < 1 / 16)
    (θ : T^(n+2)) (hθ : consE a (consE r t) + tLift (n+2) θ ∈ Ω) :
    ∀ i, |front θ i| ≤ 3 / 32 := by
  have h₀ := hsmall _ hθ 0
  have h₁ := hsmall _ hθ (Fin.succ 0)
  simp only [PiLp.add_apply, consE_apply_zero, consE_apply_succ, abs_lt] at h₀ h₁
  rw [abs_lt] at ha hr
  intro i
  fin_cases i
  · change |tLift (n+2) θ 0| ≤ 3 / 32
    rw [abs_le]
    constructor <;> linarith
  · change |tLift (n+2) θ (Fin.succ 0)| ≤ 3 / 32
    rw [abs_le]
    constructor <;> linarith

theorem coord_small {t : E^n} (ht : ‖t‖ < 1 / 8)
    {a r : ℝ} (ha : |a| < 1 / 16) (hr : |r| < 1 / 16) (i : Fin (n+2)) :
    |consE a (consE r t) i| < 1 / 4 := by
  refine Fin.cases (ha.trans (by norm_num)) (fun j => ?_) i
  refine Fin.cases (hr.trans (by norm_num)) (fun k => ?_) j
  exact (abs_coord_le_norm t k).trans_lt (ht.trans (by norm_num))

/-- The probability space, translations, and fixed tail phase for the ridge. -/
structure Data (n : ℕ) where
  c : (Fin (n+2) → ℤ) → ℂ
  γ : ℝ
  γ_nonneg : 0 ≤ γ
  γ_lt : γ < 1
  ν : Measure (Hull c γ)
  prob : IsProbabilityMeasure ν
  inv : ∀ k, MeasurePreserving (hullAct c γ k) ν ν
  t : E^n
  t_small : ‖t‖ < 1 / 8

attribute [instance] Data.prob

namespace Data

variable (D : Data n)

abbrev H := HullTwist.Space D.ν n

abbrev G := Space D.H

def R := HullTwist.rep D.ν D.inv (HullTwist.ridgeIndex (n := n))

def M : D.G →L[ℂ] D.G := lift constant (HullTwist.occ D.ν n)

theorem isStarProjection_M : IsStarProjection D.M :=
  isStarProjection_lift (constant (H := D.H)) (HullTwist.isStarProjection_occ (n := n) D.ν)

theorem gap_lt : gap D.γ < 1 := gap_lt_one D.γ_lt

def proj (B : Set (E^(n+2))) : D.G →L[ℂ] D.G :=
  lift (mode D.R 0) (D.R.spec (tLift (n+2) ⁻¹' B))

theorem isStarProjection_proj {B : Set (E^(n+2))} (hB : MeasurableSet B) :
    IsStarProjection (D.proj B) :=
  isStarProjection_lift _ (D.R.isStarProjection_spec (measurableEmbedding_tLift.measurable hB))

def Good (K : Set (E^(n+2))) (a r : ℝ) : Prop :=
  ‖D.proj {x | consE a (consE r D.t) + x ∈ interior K} - D.M‖ ≤ gap D.γ

end Data

set_option maxHeartbeats 1800000 in
/-- Uniform projection bound at almost every sufficiently small pair of phases. -/
theorem exists_stationary {K Λ : Set (E^(n+2))} (hK : Convex ℝ K)
    (hsmall : ∀ x ∈ K, ∀ i, |x i| < 1 / 32)
    (h : IsRieszBasisOfExponentials K Λ)
    (hZ : ∀ ξ ∈ Λ, ∀ i, ∃ m : ℤ, ξ i = m) :
    ∃ D : Data n, ∀ᵐ r : ℝ, ∀ᵐ a : ℝ, |a| < 1 / 16 → |r| < 1 / 16 → D.Good K a r := by
  let Ω := interior K
  have hΩm : MeasurableSet Ω := isOpen_interior.measurableSet
  have hs : ∀ x ∈ Ω, ∀ i, |x i| < 1 / 32 := fun x hx => hsmall x (interior_subset hx)
  have hΩcube : Ω ⊆ cCube (n+2) := fun x hx i => by
    have := hs x hx i
    rw [abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  have hrestrict : volume.restrict K = volume.restrict Ω :=
    Measure.restrict_congr_set
      (interior_ae_eq_of_null_frontier (Convex.addHaar_frontier volume hK)).symm
  have hΩrb : IsRieszBasisOfExponentials Ω Λ := by
    rw [isRieszBasisOfExponentials_iff] at h ⊢
    rwa [← hrestrict]
  let Kt := tLift (n+2) ⁻¹' Ω
  have hKt : MeasurableSet Kt := measurableEmbedding_tLift.measurable hΩm
  have hT := isRieszFamily_torus_of_isRieszBasis hΩcube hΩm hΩrb hZ
  obtain ⟨γ, hγ0, hγ1, hFB⟩ := exists_formBound_of_isRieszFamily hKt hT
  obtain ⟨ν, hνp, hν⟩ := exists_hullMeasure (fourierCoeffSet Kt) γ ⟨_, hFB⟩
  obtain ⟨t, ht, hae⟩ := exists_good_tail_two (HullTwist.ridge_fiber hKt hγ0 ν hν)
  let D : Data n := ⟨fourierCoeffSet Kt, γ, hγ0, hγ1, ν, hνp, hν, t, ht⟩
  refine ⟨D, ?_⟩
  filter_upwards [hae] with r hr'
  filter_upwards [hr'] with a ha' ha hr
  let z := consE a (consE r t)
  have hz : ∀ i, |z i| < 1 / 4 := coord_small ht ha hr
  have hz' : z ∈ cCube (n+2) := fun i => by
    have := hz i
    rw [abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  have hset : {θ | z + tLift (n+2) θ ∈ Ω} = {θ | tProj z + θ ∈ Kt} :=
    setOf_add_tLift_mem_eq (fun x hx i => (hs x hx i).trans (by norm_num)) hz
  have hm : MeasurableSet {θ | z + tLift (n+2) θ ∈ Ω} :=
    (measurable_const.add measurableEmbedding_tLift.measurable) hΩm
  refine mode_gap D.R hm (small_front_of_mem hs ha hr)
    (HullTwist.isStarProjection_occ D.ν) D.γ_lt ?_
  rw [hset]
  exact ha' hz'

end RieszBases.Suspension
