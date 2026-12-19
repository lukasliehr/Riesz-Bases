module

public import RieszBases.Necessity.Faces
public import RieszBases.Toolkit.ProjectionLift

@[expose] public section

/-!
# Lattice phases for the two-dimensional suspension

For the lattice spectral model, lift just the first two spectral coordinates to the
centered unit square. The resulting phases are norm continuous. On spectral vectors
carried by a smaller square the phases are uniformly close to the identity.
-/

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ}

def front (θ : T^(n+2)) : E^2 := tLift 2 ![θ 0, θ (Fin.succ 0)]

theorem front_zero (θ : T^(n+2)) : front θ 0 = tLift (n+2) θ 0 := rfl
theorem front_one (θ : T^(n+2)) : front θ 1 = tLift (n+2) θ (Fin.succ 0) := rfl

theorem measurable_front : Measurable (front (n := n)) := by
  apply measurableEmbedding_tLift.measurable.comp
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact measurable_pi_apply 0
  · exact measurable_pi_apply (Fin.succ 0)

theorem abs_tLift_le {d : ℕ} (s : T^d) (i : Fin d) : |tLift d s i| ≤ 1 / 2 := by
  have h := tLift_mem_cCube s i
  exact abs_le.2 ⟨by linarith [h.1], h.2⟩

theorem abs_front_le (θ : T^(n+2)) (i : Fin 2) : |front θ i| ≤ 1 / 2 :=
  abs_tLift_le _ _

theorem norm_phase_sub_one_le {u v : E^2} {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    ‖e u v - 1‖ ≤ 8 * (2 * a * b) := by
  rw [e_eq_exp_ofReal_mul_I, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  refine mul_le_mul (by linarith [Real.pi_lt_four]) ?_ (abs_nonneg _) (by norm_num)
  have he : ⟪u,v⟫_ℝ = v 0 * u 0 + v 1 * u 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, show 2 * a * b = b * a + b * a by ring]
  exact add_le_add (mul_le_mul (hv 0) (hu 0) (abs_nonneg _) hb)
    (mul_le_mul (hv 1) (hu 1) (abs_nonneg _) hb)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  (R : UnitaryRepZd (n + 2) H)

def phaseComp (u : E^2) (j : ℕ) :=
  mulL2 (R.modelMeasure j) (fun θ => e u (front θ)) ((measurable_e u).comp measurable_front)
    1 (fun _ => (norm_e _ _).le)

theorem phaseComp_le (u : E^2) (j : ℕ) (f : Lp ℂ 2 (R.modelMeasure j)) :
    ‖phaseComp R u j f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  unfold phaseComp
  filter_upwards [coeFn_mulL2 _ _ _ _ _ f] with θ hθ
  rw [hθ, norm_mul, norm_e, one_mul]

/-- Continuous extension in the leading coordinates, using the centered lifts. -/
def phase (u : E^2) : H →L[ℂ] H :=
  R.modelV.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    lpMap (phaseComp R u) (phaseComp_le R u) ∘L
    R.modelV.toContinuousLinearEquiv.toContinuousLinearMap

theorem modelV_phase (u : E^2) (x : H) (j : ℕ) :
    R.modelV (phase R u x) j =ᵐ[R.modelMeasure j] fun θ => e u (front θ) * R.modelV x j θ := by
  change R.modelV (R.modelV.symm _) j =ᵐ[R.modelMeasure j] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact coeFn_mulL2 _ _ _ _ _ _

theorem phase_add (u v : E^2) (x : H) : phase R (u + v) x = phase R u (phase R v x) := by
  apply R.modelV.injective
  refine lp.ext (funext fun j => Lp.ext ?_)
  filter_upwards [modelV_phase R (u + v) x j, modelV_phase R u (phase R v x) j,
    modelV_phase R v x j] with θ h₁ h₂ h₃
  rw [h₁, h₂, h₃, e_add_left, mul_assoc]

theorem phase_zero (x : H) : phase R 0 x = x := by
  apply R.modelV.injective
  refine lp.ext (funext fun j => Lp.ext ?_)
  filter_upwards [modelV_phase R 0 x j] with θ h
  rw [h, e_zero_left, one_mul]

theorem norm_phase (u : E^2) (x : H) : ‖phase R u x‖ = ‖x‖ := by
  have hle : ∀ (v : E^2) (y : H), ‖phase R v y‖ ≤ ‖y‖ := by
    intro v y
    rw [← R.modelV.norm_map (phase R v y), ← R.modelV.norm_map y]
    refine lp.norm_mono (by norm_num) fun j => Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [modelV_phase R v y j] with θ hθ
    rw [hθ, norm_mul, norm_e, one_mul]
  refine le_antisymm (hle u x) ?_
  have h := hle (-u) (phase R u x)
  rwa [← phase_add, neg_add_cancel, phase_zero] at h

theorem phase_spec (u : E^2) {B : Set (T^(n+2))} (hB : MeasurableSet B) (x : H) :
    phase R u (R.spec B x) = R.spec B (phase R u x) := by
  apply R.modelV.injective
  refine lp.ext (funext fun j => Lp.ext ?_)
  have hspec : ∀ y, R.modelV (R.spec B y) j =ᵐ[R.modelMeasure j]
      fun θ => B.indicator 1 θ * R.modelV y j θ := by
    intro y
    rw [R.modelV_spec, R.specL_apply]
    exact coeFn_indL2 hB _
  filter_upwards [modelV_phase R u (R.spec B x) j, modelV_phase R u x j,
    hspec x, hspec (phase R u x)] with θ h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₃, h₂, mul_left_comm]

theorem phase_sub_le (u : E^2) (x : H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, ∀ᵐ θ ∂(R.modelMeasure j), R.modelV x j θ ≠ 0 → ‖e u (front θ) - 1‖ ≤ C) :
    ‖phase R u x - x‖ ≤ C * ‖x‖ := by
  rw [← R.modelV.norm_map (phase R u x - x), ← R.modelV.norm_map x, map_sub,
    ← Real.norm_of_nonneg hC, ← norm_smul]
  refine lp.norm_mono (by norm_num) fun j => ?_
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (R.modelV (phase R u x) j) (R.modelV x j),
    modelV_phase R u x j, h j] with θ h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, ← sub_one_mul, norm_mul]
  by_cases hx : R.modelV x j θ = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_right (h₃ hx) (norm_nonneg _)

theorem continuous_phase (x : H) : Continuous fun u => phase R u x := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨8 * ‖x‖, by positivity⟩) ?_).continuous
  intro u v
  change dist (phase R u x) (phase R v x) ≤ 8 * ‖x‖ * dist u v
  rw [dist_eq_norm, dist_eq_norm, show phase R u x = phase R (u-v) (phase R v x) by
    rw [← phase_add, sub_add_cancel]]
  have h := phase_sub_le R (u-v) (phase R v x) (C := 8 * (2 * ‖u-v‖ * (1/2))) (by positivity)
    (fun j => ae_of_all _ fun θ _ => norm_phase_sub_one_le (norm_nonneg _) (by norm_num)
      (fun i => (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (u-v) i)) (abs_front_le θ))
  rw [norm_phase] at h
  exact h.trans_eq (by ring)

/-- Uniform overlap of a low spectral band with the constant suspension mode. -/
theorem phase_sub_le_small (s : T^2) {B : Set (T^(n+2))} (hB : MeasurableSet B)
    (hsmall : ∀ θ ∈ B, ∀ i, |front θ i| ≤ 3 / 32) {x : H} (hx : R.spec B x = x) :
    ‖phase R (tLift 2 s) x - x‖ ≤ 3 / 4 * ‖x‖ := by
  refine phase_sub_le R _ _ (by norm_num) fun j => ?_
  have hx' : indL2 (R.modelMeasure j) B (R.modelV x j) = R.modelV x j := by
    rw [← R.specL_apply, ← R.modelV_spec, hx]
  have hae := coeFn_indL2 hB (R.modelV x j)
  rw [hx'] at hae
  filter_upwards [hae] with θ hθ
  intro hne
  have hmem : θ ∈ B := by
    by_contra hb
    exact hne (by simpa [hb] using hθ)
  exact (norm_phase_sub_one_le (by norm_num) (by norm_num) (abs_tLift_le s)
    (hsmall θ hmem)).trans (by norm_num)

end RieszBases.Suspension
