module

public import RieszBases.Necessity.Suspension.Intertwine
public import RieszBases.Necessity.Cutoff.Flow

@[expose] public section

/-!
# Projections on the product realization

The joint multiplication model gives projections for Borel sets, and
in particular the line and point projections in the two real variables.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ}

def lead (x : E^(n+2)) : E^2 := WithLp.toLp 2 ![x 0,x (Fin.succ 0)]

theorem continuous_lead : Continuous (lead (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 _ 0
  · exact PiLp.continuous_apply 2 _ (Fin.succ 0)

def lineSet (n : ℕ) (v : E^2) (a : ℝ) : Set (E^(n+2)) :=
  {x | ⟪v,lead x⟫_ℝ = a}

def pointSet (n : ℕ) (u : E^2) : Set (E^(n+2)) := {x | lead x = u}

theorem measurableSet_lineSet (v : E^2) (a : ℝ) : MeasurableSet (lineSet n v a) :=
  (isClosed_eq (continuous_const.inner continuous_lead) continuous_const).measurableSet

theorem measurableSet_pointSet (u : E^2) : MeasurableSet (pointSet n u) :=
  (isClosed_eq continuous_lead continuous_const).measurableSet

theorem inner_pack_zero (v : E^2) (x : E^(n+2)) : ⟪pack v (0 : Fin n → ℤ),x⟫_ℝ =
    ⟪v,lead x⟫_ℝ := by
  have he : x = consE (x 0) (consE (x (Fin.succ 0)) (tailE (tailE x))) :=
    ((congrArg (consE (x 0)) (consE_tailE (tailE x))).trans (consE_tailE x)).symm
  have hz : intVec (0 : Fin n → ℤ) = 0 := by ext i; simp [intVec]
  conv_lhs => rw [he,pack,inner_consE,inner_consE,hz,inner_zero_left,add_zero]
  simp [lead,PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

theorem exp_pack_zero (v : E^2) (x : E^(n+2)) :
    e (pack v (0 : Fin n → ℤ)) x = e v (lead x) := by
  rw [e_eq_exp_ofReal_mul_I,e_eq_exp_ofReal_mul_I,inner_pack_zero]

namespace Data

variable (D : Data n)

def cut (B : Set (E^(n+2))) : D.W →L[ℂ] D.W :=
  D.U.conjStarAlgEquiv (spec D.R B)

theorem cut_apply (B : Set (E^(n+2))) (x : D.W) :
    D.cut B x = D.U (spec D.R B (D.U.symm x)) := rfl

theorem cut_mul {B C : Set (E^(n+2))} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    D.cut B * D.cut C = D.cut (B ∩ C) :=
  (map_mul D.U.conjStarAlgEquiv (spec D.R B) (spec D.R C)).symm.trans
    (congrArg D.U.conjStarAlgEquiv (spec_mul_spec D.R hB hC))

private theorem isStarProjection_conj {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : H ≃ₗᵢ[ℂ] F) {A : H →L[ℂ] H} (hA : IsStarProjection A) :
    IsStarProjection (V.conjStarAlgEquiv A) where
  isIdempotentElem := by
    change V.conjStarAlgEquiv A * V.conjStarAlgEquiv A = _
    rw [← map_mul, hA.isIdempotentElem.eq]
  isSelfAdjoint := by
    change star (V.conjStarAlgEquiv A) = _
    rw [← map_star, hA.isSelfAdjoint.star_eq]

theorem isStarProjection_cut {B : Set (E^(n+2))} (hB : MeasurableSet B) :
    IsStarProjection (D.cut B) :=
  isStarProjection_conj D.U (isStarProjection_spec D.R hB)

theorem fourier_cut {B : Set (E^(n+2))} (hB : MeasurableSet B) (x : D.W) (i : Block) :
    D.fourier (D.cut B x) i =ᵐ[D.R.modelMeasure i.1]
      fun θ => (freq i.2 ⁻¹' B).indicator 1 θ * D.fourier x i θ := by
  have h : D.U.symm (D.cut B x) = spec D.R B (D.U.symm x) := D.U.symm_apply_apply _
  exact (congrArg (fun z : D.G => (model D.R z i : (T^(n+2)) → ℂ)) h).eventuallyEq.trans
    (coeFn_model_spec D.R hB _ i)

set_option maxHeartbeats 600000 in
theorem twist_commute_cut (v : E^2) (m : Tail n) {B : Set (E^(n+2))} (hB : MeasurableSet B) :
    Commute (D.twist v m) (D.cut B) := by
  refine ContinuousLinearMap.ext fun x => ?_
  change D.twist v m (D.cut B x) = D.cut B (D.twist v m x)
  apply D.fourier.injective
  refine lp.ext (funext fun i => Lp.ext ?_)
  filter_upwards [D.fourier_twist v m (D.cut B x) i,D.fourier_cut hB x i,
    D.fourier_cut hB (D.twist v m x) i,D.fourier_twist v m x i] with θ h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

def line (v : E^2) (a : ℝ) := D.cut (lineSet n v a)
def point (u : E^2) := D.cut (pointSet n u)
def fixed (v : E^2) := D.line v 0
def joint := D.point 0

theorem line_proj (v : E^2) (a : ℝ) : IsStarProjection (D.line v a) :=
  D.isStarProjection_cut (measurableSet_lineSet v a)

theorem point_proj (u : E^2) : IsStarProjection (D.point u) :=
  D.isStarProjection_cut (measurableSet_pointSet u)

theorem fixed_proj (v : E^2) : IsStarProjection (D.fixed v) := D.line_proj v 0
theorem joint_proj : IsStarProjection D.joint := D.point_proj 0

theorem fixed_mul_fixed (v w : E^2)
    (h : ∀ z, ⟪v,z⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 → z = 0) :
    D.fixed v * D.fixed w = D.joint := by
  have he : lineSet n v 0 ∩ lineSet n w 0 = pointSet n 0 := by
    ext x
    change (⟪v,lead x⟫_ℝ = 0 ∧ ⟪w,lead x⟫_ℝ = 0) ↔ lead x = 0
    exact ⟨fun hx => h _ hx.1 hx.2, fun hx => by rw [hx]; simp⟩
  exact (D.cut_mul (measurableSet_lineSet v 0) (measurableSet_lineSet w 0)).trans
    (congrArg D.cut he)

/-- Spectral model associated with a single real linear functional. -/
def scalar (w : E^(n+2)) : Cutoff.Model D.W Block (T^(n+2)) where
  μ := fun i => D.R.modelMeasure i.1
  b := fun i θ => ⟪w, freq i.2 θ⟫_ℝ
  V := D.fourier
  meas i := measurable_const.inner (measurable_freq i.2)

theorem scalar_proj (w : E^(n+2)) {B : Set ℝ} (hB : MeasurableSet B) :
    (D.scalar w).proj hB = D.cut {x | ⟪w,x⟫_ℝ ∈ B} := by
  refine ContinuousLinearMap.ext fun x => ((D.scalar w).proj_acts hB x).unique ?_
  intro i
  have hm : MeasurableSet {y | ⟪w,y⟫_ℝ ∈ B} :=
    (measurable_const.inner measurable_id) hB
  refine (D.fourier_cut hm x i).trans (ae_of_all _ fun θ => ?_)
  change (freq i.2 ⁻¹' {y | ⟪w,y⟫_ℝ ∈ B}).indicator 1 θ * D.fourier x i θ =
    B.indicator 1 ⟪w,freq i.2 θ⟫_ℝ * D.fourier x i θ
  by_cases h : ⟪w,freq i.2 θ⟫_ℝ ∈ B <;> simp [h]

theorem scalar_flow (w : E^(n+2)) (s : ℝ) :
    (D.scalar w).flow s = D.U.conjStarAlgEquiv (flow D.R (s • w)) := by
  refine ContinuousLinearMap.ext fun x => ((D.scalar w).flow_acts s x).unique ?_
  intro i
  have h := D.U.symm_apply_apply (flow D.R (s • w) (D.U.symm x))
  exact (congrArg (fun z : D.G => (model D.R z i : (T^(n+2)) → ℂ)) h).eventuallyEq.trans
    (direction_acts D.R w s (D.U.symm x) i)

end Data

end RieszBases.Suspension
