module

public import RieszBases.Necessity.Suspension.Phase
public import RieszBases.Necessity.Suspension.Lift

@[expose] public section

/-!
# Suspension modes and the stationary comparison

On the unit torus in the suspension variables, the modes are the ordinary
Fourier modes multiplied by a phase determined by the lattice representation.
The constant embedding is independent of all spectral parameters.
-/

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

scoped instance circleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
scoped instance circleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
scoped instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

abbrev Space (H : Type*) [NormedAddCommGroup H] :=
  Lp H 2 (volume : Measure (T^2))

abbrev Index := Fin 2 → ℤ

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def constant : H →ₗᵢ[ℂ] Space H where
  toLinearMap := Lp.constₗ 2 volume ℂ
  norm_map' x := by
    change ‖Lp.const 2 (volume : Measure (T^2)) x‖ = ‖x‖
    rw [Lp.norm_const _ _ _ (by norm_num)]
    rw [probReal_univ, Real.one_rpow, mul_one]

theorem coeFn_constant (x : H) :
    (constant x : (T^2) → H) =ᵐ[volume] fun _ => x :=
  Lp.coeFn_const 2 volume x

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  (R : UnitaryRepZd (n + 2) H)

def modeFn (k : Index) (x : H) (s : T^2) : H :=
  mFourier k s • phase R (tLift 2 s) x

theorem norm_modeFn (k : Index) (x : H) (s : T^2) : ‖modeFn R k x s‖ = ‖x‖ := by
  rw [modeFn, norm_smul, norm_mFourier_apply, one_mul, norm_phase]

theorem modeFn_memLp (k : Index) (x : H) : MemLp (modeFn R k x) 2 volume := by
  refine MemLp.of_bound ?_ ‖x‖ (ae_of_all _ fun s => (norm_modeFn R k x s).le)
  exact (mFourier k).continuous.aestronglyMeasurable.smul
    ((continuous_phase R x).stronglyMeasurable.comp_measurable
      measurableEmbedding_tLift.measurable).aestronglyMeasurable

def modeVal (k : Index) (x : H) : Space H :=
  (modeFn_memLp R k x).toLp _

theorem coeFn_modeVal (k : Index) (x : H) :
    (modeVal R k x : (T^2) → H) =ᵐ[volume] modeFn R k x :=
  (modeFn_memLp R k x).coeFn_toLp

/-- Inclusion of the suspension mode with integer index `k`. -/
def mode (k : Index) : H →ₗᵢ[ℂ] Space H where
  toFun := modeVal R k
  map_add' x y := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (modeVal R k x) (modeVal R k y), coeFn_modeVal R k x,
      coeFn_modeVal R k y, coeFn_modeVal R k (x+y)] with s h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, h₃, h₄, modeFn, map_add, smul_add]
    rfl
  map_smul' c x := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul c (modeVal R k x), coeFn_modeVal R k x,
      coeFn_modeVal R k (c • x)] with s h₁ h₂ h₃
    rw [RingHom.id_apply, h₁, Pi.smul_apply, h₂, h₃, modeFn, map_smul, smul_comm]
    rfl
  norm_map' x := by
    have h : ∀ᵐ s ∂volume, ‖modeVal R k x s‖ = ‖constant x s‖ := by
      filter_upwards [coeFn_modeVal R k x, coeFn_constant x] with s h₁ h₂
      rw [h₁, h₂, norm_modeFn]
    exact (le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ he => he.le))
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ he => he.ge))).trans (constant.norm_map x)

theorem coeFn_mode (k : Index) (x : H) :
    (mode R k x : (T^2) → H) =ᵐ[volume] fun s => mFourier k s • phase R (tLift 2 s) x :=
  coeFn_modeVal R k x

theorem coeFn_mode_zero (x : H) :
    (mode R 0 x : (T^2) → H) =ᵐ[volume] fun s => phase R (tLift 2 s) x := by
  filter_upwards [coeFn_mode R 0 x] with s h
  simp [h, mFourier_zero]

theorem mode_cross {B : Set (T^(n+2))} (hB : MeasurableSet B) (x y : H) :
    ⟪constant (R.spec B x), mode R 0 y⟫_ℂ = ⟪constant x, mode R 0 (R.spec B y)⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constant (R.spec B x), coeFn_constant x,
    coeFn_mode_zero R y, coeFn_mode_zero R (R.spec B y)] with s h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, R.inner_spec_left hB, phase_spec R _ hB]

theorem mode_sub_constant_le {B : Set (T^(n+2))} (hB : MeasurableSet B)
    (hsmall : ∀ θ ∈ B, ∀ i, |front θ i| ≤ 3 / 32) (x : H) (hx : R.spec B x = x) :
    ‖mode R 0 x - constant x‖ ≤ 3 / 4 * ‖x‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := constant x) ?_).trans_eq
    (congrArg (fun a : ℝ => 3 / 4 * a) (constant.norm_map x))
  filter_upwards [Lp.coeFn_sub (mode R 0 x) (constant x),
    coeFn_constant x, coeFn_mode_zero R x] with s h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃]
  exact phase_sub_le_small R s hB hsmall hx

def gap (γ : ℝ) : ℝ := Real.sqrt (1 - (1 / 4 * (1 - γ))^2)

theorem gap_lt_one {γ : ℝ} (hγ : γ < 1) : gap γ < 1 := by
  rw [gap, Real.sqrt_lt' one_pos]
  have h : 0 < 1 - γ := by linarith
  nlinarith [sq_pos_of_pos h]

/-- Comparison with the stationary occupancy projection in the suspension. -/
theorem mode_gap {B : Set (T^(n+2))} (hB : MeasurableSet B)
    (hsmall : ∀ θ ∈ B, ∀ i, |front θ i| ≤ 3 / 32)
    {M : H →L[ℂ] H} (hM : IsStarProjection M)
    {γ : ℝ} (hγ : γ < 1) (hgap : ‖R.spec B - M‖ ≤ γ) :
    ‖lift (mode R 0) (R.spec B) - lift constant M‖ ≤ gap γ := by
  unfold gap
  have hh := norm_lift_sub_lift_le (H := H) (G := Space H) (P := R.spec B) (M := M)
    constant (mode R 0) (R.isStarProjection_spec hB) hM hγ hgap
    (mode_cross R hB) (mode_sub_constant_le R hB hsmall)
  exact hh.1

end RieszBases.Suspension
