module

public import RieszBases.Necessity.Suspension.Carry
public import RieszBases.Necessity.Suspension.Joint
public import RieszBases.Necessity.Cutoff.Model

@[expose] public section

/-!
# Continuous shifts in the multiplication model

For arbitrary real directions the shifts are unitary spectral phases. For
integer tail displacements their action is the concrete suspension shift.
-/

open MeasureTheory Set Filter Topology UnitAddTorus ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  (R : UnitaryRepZd (n+2) H)

/-- The one-dimensional multiplier model in a fixed direction. -/
def direction (w : E^(n+2)) : Cutoff.Model (Space H) Block (T^(n+2)) where
  μ := fun i => R.modelMeasure i.1
  b := fun i θ => ⟪w, freq i.2 θ⟫_ℝ
  V := model R
  meas i := measurable_const.inner (measurable_freq i.2)

theorem direction_proj (w : E^(n+2)) {B : Set ℝ} (hB : MeasurableSet B) :
    (direction R w).proj hB = spec R {x | ⟪w,x⟫_ℝ ∈ B} := by
  refine ContinuousLinearMap.ext fun x => ((direction R w).proj_acts hB x).unique ?_
  intro i
  have hm : MeasurableSet {y | ⟪w,y⟫_ℝ ∈ B} :=
    (measurable_const.inner measurable_id) hB
  refine (coeFn_model_spec R hm x i).trans (ae_of_all _ fun θ => ?_)
  change (freq i.2 ⁻¹' {y | ⟪w,y⟫_ℝ ∈ B}).indicator 1 θ * model R x i θ =
    B.indicator 1 ⟪w,freq i.2 θ⟫_ℝ * model R x i θ
  by_cases h : ⟪w,freq i.2 θ⟫_ℝ ∈ B <;> simp [h]

def flow (w : E^(n+2)) : Space H →L[ℂ] Space H :=
  (direction R w).mult (f := Cutoff.phase) (by unfold Cutoff.phase; fun_prop)
    (fun t => (Cutoff.phase_norm t).le)

theorem model_flow (w : E^(n+2)) (x : Space H) (i : Block) :
    model R (flow R w x) i =ᵐ[R.modelMeasure i.1]
      fun θ => e w (freq i.2 θ) * model R x i θ := by
  have h : ∀ a : E^(n+2), Cutoff.phase ⟪w,a⟫_ℝ = e w a := by
    intro a
    rw [e_eq_exp_ofReal_mul_I, Cutoff.phase, mul_comm _ (2 * Real.pi)]
  simp_rw [← h]
  exact (direction R w).mult_acts (f := Cutoff.phase) (by unfold Cutoff.phase; fun_prop)
    (fun t => (Cutoff.phase_norm t).le) x i

theorem direction_acts (w : E^(n+2)) (t : ℝ) (x : Space H) :
    (direction R w).Acts x (flow R (t • w) x) (fun b => Cutoff.phase (t*b)) := by
  intro i
  refine (model_flow R _ _ i).trans (ae_of_all _ fun θ => ?_)
  change e (t • w) (freq i.2 θ) * model R x i θ =
    Cutoff.phase (t * ⟪w,freq i.2 θ⟫_ℝ) * model R x i θ
  rw [e_eq_exp_ofReal_mul_I, real_inner_smul_left, Cutoff.phase, mul_comm _ (2 * Real.pi)]

theorem flow_zero : flow R 0 = 1 := by
  refine ContinuousLinearMap.ext fun x => (model R).injective (lp.ext (funext fun i => Lp.ext ?_))
  filter_upwards [model_flow R 0 x i] with θ h
  rw [h,e_zero_left,one_mul]
  rfl

theorem flow_add (v w : E^(n+2)) : flow R (v+w) = flow R v * flow R w := by
  refine ContinuousLinearMap.ext fun x => ?_
  change flow R (v+w) x = flow R v (flow R w x)
  apply (model R).injective
  refine lp.ext (funext fun i => Lp.ext ?_)
  filter_upwards [model_flow R (v+w) x i, model_flow R v (flow R w x) i,
    model_flow R w x i] with θ h₁ h₂ h₃
  rw [h₁,h₂,h₃,e_add_left,mul_assoc]

theorem norm_flow (w : E^(n+2)) (x : Space H) : ‖flow R w x‖ = ‖x‖ := by
  have hle : ∀ v y, ‖flow R v y‖ ≤ ‖y‖ := by
    intro v y
    rw [← (model R).norm_map (flow R v y), ← (model R).norm_map y]
    refine lp.norm_mono (by norm_num) fun i => Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [model_flow R v y i] with θ h
    rw [h,norm_mul,norm_e,one_mul]
  have h := hle (-w) (flow R w x)
  change ‖(flow R (-w) * flow R w) x‖ ≤ _ at h
  rw [← flow_add, neg_add_cancel, flow_zero] at h
  exact le_antisymm (hle w x) h

theorem continuous_flow (w : E^(n+2)) (x : Space H) :
    Continuous fun t : ℝ => flow R (t • w) x := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  refine tendsto_iff_seq_tendsto.2 fun u hu => ?_
  exact Cutoff.Model.Acts.tendsto (fun j => direction_acts R w (u j) x)
    (direction_acts R w t x) zero_le_one (fun _ _ => (Cutoff.phase_norm _).le)
    (fun _ => (Cutoff.phase_norm _).le)
    (fun b => (show Continuous fun t : ℝ => Cutoff.phase (t * b) by
      unfold Cutoff.phase; fun_prop).continuousAt.tendsto.comp hu)

def pack (v : E^2) (m : Fin n → ℤ) := consE (v 0) (consE (v 1) (intVec m))

theorem exp_pack (v : E^2) (m : Fin n → ℤ) (k : Index) (θ : T^(n+2)) :
    e (pack v m) (freq k θ) =
      e (intVec k) v * (e v (front θ) * mFourier (pair 0 m) θ) := by
  have ht : tLift n (Fin.tail (Fin.tail θ)) = tailE (tailE (tLift (n+2) θ)) := rfl
  have hf : tLift (n+2) θ = consE (front θ 0)
      (consE (front θ 1) (tLift n (Fin.tail (Fin.tail θ)))) := by
    rw [ht, front_zero, front_one]
    exact ((congrArg (consE (tLift (n+2) θ 0)) (consE_tailE (tailE (tLift (n+2) θ)))).trans
      (consE_tailE (tLift (n+2) θ))).symm
  have h₀ : intVec (0 : Index) = 0 := by ext i; simp [intVec]
  have hinner : ∀ x y : E^2, ⟪x,y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
    intro x y
    simp [PiLp.inner_apply, Fin.sum_univ_two,mul_comm]
  rw [mFourier_pair, h₀, e_zero_left, one_mul, ← e_intVec_tLift, freq, e_add_right, hf,
    pack, shiftVec]
  simp only [e, inner_consE, inner_zero_right, hinner, intVec,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem flow_mode (v : E^2) (m : Fin n → ℤ) (k : Index) (x : H) :
    flow R (pack v m) (mode R k x) =
      mode R k (e (intVec k) v • phase R v (R.S (pair 0 m) x)) := by
  apply (model R).injective
  refine lp.ext (funext ?_)
  rintro ⟨j,l⟩
  refine Lp.ext ((model_flow R _ _ (j,l)).trans ?_)
  by_cases h : k = l
  · subst l
    rw [model_mode,model_mode,map_smul,lp.coeFn_smul,Pi.smul_apply]
    have hS : R.modelV (R.S (pair 0 m) x) j =ᵐ[R.modelMeasure j]
        fun θ => mFourier (pair 0 m) θ * R.modelV x j θ := by
      rw [R.modelV_S, charOp]; exact coeFn_mulL2 _ _ _ _ _ _
    filter_upwards [hS, modelV_phase R v (R.S (pair 0 m) x) j,
      Lp.coeFn_smul (e (intVec k) v) (R.modelV (phase R v (R.S (pair 0 m) x)) j)]
      with θ h₁ h₂ h₃
    rw [h₃, Pi.smul_apply, smul_eq_mul, h₂, h₁, exp_pack]
    ring
  · rw [model_mode_ne R _ h, model_mode_ne R _ h]
    filter_upwards [Lp.coeFn_zero ℂ 2 (R.modelMeasure j)] with θ hθ
    change e (pack v m) (freq l θ) * (0 : Lp ℂ 2 (R.modelMeasure j)) θ =
      (0 : Lp ℂ 2 (R.modelMeasure j)) θ
    rw [hθ, Pi.zero_apply, mul_zero]

theorem coeFn_flow_mode (v : E^2) (m : Fin n → ℤ) (k : Index) (x : H) :
    (flow R (pack v m) (mode R k x) : (T^2) → H) =ᵐ[volume]
      fun s => R.S (pair (carry v s) m) (mode R k x (rot v s)) := by
  rw [flow_mode]
  filter_upwards [coeFn_mode R k (e (intVec k) v • phase R v (R.S (pair 0 m) x)),
    (measurePreserving_rot v).quasiMeasurePreserving.ae_eq_comp (coeFn_mode R k x)]
    with s h₁ h₂
  simp only [Function.comp_apply] at h₂
  rw [h₁,h₂,shift_mode]

end RieszBases.Suspension
