module

public import RieszBases.Necessity.Cutoff.Transfer

@[expose] public section

/-!
# Phase shifts and the spectral calculus used by the stationary form
-/

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

open CircleCut

variable {H J A X K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

theorem phase_lipschitz (x y : ℝ) :
    ‖phase x - phase y‖ ≤ (2 * Real.pi) * |x-y| := by
  have he : (phase (x-y) - 1) * phase y = phase x - phase y := by
    rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
  rw [← he, norm_mul, phase_norm, mul_one]
  rw [mul_comm (2 * Real.pi)]
  simpa only [phase, mul_comm Complex.I, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := (x-y)*(2*Real.pi))

namespace Model

variable (d : Model H J A)

def flow (s : ℝ) : H →L[ℂ] H :=
  d.mult (f := fun b => phase (s*b))
    (continuous_phase.comp (continuous_const.mul continuous_id)).measurable
    (fun _ => (phase_norm _).le)

theorem flow_acts (s : ℝ) (x : H) :
    d.Acts x (d.flow s x) (fun b => phase (s*b)) := d.mult_acts _ _ _

@[simp] theorem flow_zero (x : H) : d.flow 0 x = x :=
  Model.Acts.unique (d.flow_acts _ _) ((Model.Acts.self _).congr (by simp))

theorem flow_add (s t : ℝ) (x : H) : d.flow (s+t) x = d.flow s (d.flow t x) :=
  Model.Acts.unique (d.flow_acts _ _) (((d.flow_acts _ _).mul
    (d.flow_acts _ _)).congr (by simp [add_mul, phase_add]))

@[simp] theorem flow_norm (s : ℝ) (x : H) : ‖d.flow s x‖ = ‖x‖ := by
  have h (u : ℝ) (y : H) := (d.flow_acts u y).norm_le zero_le_one fun _ => (phase_norm _).le
  exact le_antisymm (by simpa using h s x) (by simpa [← flow_add] using h (-s) (d.flow s x))

theorem flow_continuous (x : H) : Continuous (fun t => d.flow t x) := by
  refine continuous_iff_seqContinuous.mpr fun y t ht => ?_
  exact Model.Acts.tendsto (fun n => d.flow_acts _ _) (d.flow_acts _ _)
    zero_le_one (fun _ _ => (phase_norm _).le) (fun _ => (phase_norm _).le)
    fun b => (continuous_phase.tendsto _).comp (ht.mul_const b)


theorem flow_proj_sub_le {S : Set ℝ} (h : MeasurableSet S) {a δ : ℝ} (hδ : 0 ≤ δ)
    (hs : ∀ b ∈ S, |b-a| ≤ δ) (t : ℝ) (x : H) :
    ‖d.flow t (d.proj h x) - phase (t*a) • d.proj h x‖ ≤
      ((2 * Real.pi) * |t| * δ) * ‖x‖ := by
  refine (((d.flow_acts _ _).mul (d.proj_acts _ _)).sub
    ((d.proj_acts _ _).smul _)).norm_le (by positivity) ?_
  intro b
  rw [← sub_mul]
  by_cases hb : b ∈ S
  · rw [Set.indicator_of_mem hb, Pi.one_apply, mul_one]
    refine (phase_lipschitz _ _).trans ?_
    rw [← mul_sub, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs b hb) (by positivity)
  rw [Set.indicator_of_notMem hb, mul_zero, norm_zero]
  positivity

theorem proj_idem {S : Set ℝ} (h : MeasurableSet S) (x : H) :
    d.proj h (d.proj h x) = d.proj h x := by
  apply Model.Acts.unique _ (d.proj_acts _ _)
  exact ((d.proj_acts _ _).mul (d.proj_acts _ _)).congr (by
    intro b; by_cases hb : b ∈ S <;> simp [hb])

theorem norm_proj_le {S : Set ℝ} (h : MeasurableSet S) (x : H) :
    ‖d.proj h x‖ ≤ ‖x‖ := by
  simpa using (d.proj_acts h x).norm_le zero_le_one (norm_indicator_one_le _)

end Model

variable {p : Pairing X K} {ι : X →ₗ[ℂ] H} {d : Model H J A} (o : Orbit p ι d)

theorem Orbit.flow_realize (s : ℝ) (x : X) : d.flow s (ι x) = ι (o.T s x) :=
  Model.Acts.unique (d.flow_acts _ _) (o.diag s x)

include o in
theorem Orbit.flow_ball (s : ℝ) {a : ℝ} {x : H} (hx : x ∈ ball p ι a) :
    d.flow s x ∈ ball p ι a := by
  refine map_mem_closure (d.flow s).continuous hx ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨o.T s y, (o.bound _ _).trans hy, (o.flow_realize _ _).symm⟩

theorem ball_nonneg {a : ℝ} {x : H} (hx : x ∈ ball p ι a) : 0 ≤ a := by
  obtain ⟨_, y, hy, _⟩ := closure_nonempty_iff.mp ⟨_, hx⟩
  exact (gauge_nonneg _ _).trans hy

theorem ball_norm (h : ∀ x, ‖ι x‖ ≤ gauge p x) {a : ℝ} {x : H}
    (hx : x ∈ ball p ι a) : ‖x‖ ≤ a := by
  refine (isClosed_le continuous_norm continuous_const).closure_subset_iff.mpr ?_ hx
  rintro _ ⟨y, hy, rfl⟩
  exact (h y).trans hy

include o in
theorem Orbit.cutoff_Ioi (a : ℝ) (x : H) {M : ℝ} (hx : x ∈ ball p ι M) :
    d.proj (measurableSet_Ioi (a := a)) x ∈ ball p ι (4*M) := by
  have he : Tendsto (fun n : ℕ => d.proj (measurableSet_Ici (a := a + 1/(n+1:ℝ))) x)
      atTop (𝓝 (d.proj (measurableSet_Ioi (a := a)) x)) := by
    refine Model.Acts.tendsto (fun _ => d.proj_acts _ _) (d.proj_acts _ _)
      zero_le_one (fun _ => norm_indicator_one_le _) (norm_indicator_one_le _) ?_
    intro b
    apply tendsto_const_nhds.congr'
    by_cases hab : a < b
    · have hlim : Tendsto (fun n : ℕ => a + 1/(n+1:ℝ)) atTop (𝓝 a) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add a
      filter_upwards [hlim.eventually (gt_mem_nhds hab)] with n hn
      simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ici, ite_eq_left hn.le, ite_eq_left hab]
    filter_upwards with n
    have hh : ¬ a + 1/(n+1:ℝ) ≤ b := by linarith [show 0 < 1 / (n+1:ℝ) by positivity]
    simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ici, ite_eq_right hh, ite_eq_right hab]
  exact isClosed_closure.mem_of_tendsto he (Eventually.of_forall fun _ => o.cutoff_Ici _ _ hx)


include o in
theorem Orbit.cutoff_singleton (a : ℝ) (x : H) {M : ℝ} (hx : x ∈ ball p ι M) :
    d.proj (measurableSet_singleton a) x ∈ ball p ι (8*M) := by
  have he := (d.proj_acts (measurableSet_Ici (a := a)) x).sub
    (d.proj_acts (measurableSet_Ioi (a := a)) x)
  rw [Model.Acts.unique (d.proj_acts _ _) (he.congr (g := ({a} : Set ℝ).indicator 1) ?_),
    show (8:ℝ)*M = 4*M + 4*M by ring]
  · exact ball_sub (o.cutoff_Ici a x hx) (o.cutoff_Ioi a x hx)
  intro t
  rcases lt_trichotomy t a with h | h | h
  · simp [h.not_ge, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.le, h.ne']

end RieszBases.Cutoff
