module

public import RieszBases.Necessity.Cutoff.Integral

@[expose] public section

/-!
# Smooth averages of shifted intervals

An average of translates of a bounded interval cut against a normalized
bump equals a Fourier integral of the phase group. Half-open intervals
make their projection families left continuous, including at atoms.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ContDiff Convolution

noncomputable section

namespace RieszBases.Cutoff

variable {H J A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] (d : Model H J A)

def Model.slide (a b : ℝ) (x : H) (t : ℝ) :=
  d.proj (measurableSet_Ico (a := a+t) (b := b+t)) x

private def lower (n : ℕ) (t : ℝ) : ℝ := ⌊t*(n+1:ℝ)⌋ / (n+1:ℝ)

private theorem lower_le (n : ℕ) (t : ℝ) : lower n t ≤ t :=
  (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

private theorem lower_tendsto (t : ℝ) : Tendsto (fun n => lower n t) atTop (𝓝 t) := by
  have ht : Tendsto (fun n : ℕ => t - 1/(n+1:ℝ)) atTop (𝓝 t) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_
    (fun n => lower_le n t)
  intro n
  unfold lower
  rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith [Int.lt_floor_add_one (t*(n+1:ℝ))]

theorem Model.measurable_slide (a b : ℝ) (x : H) : StronglyMeasurable (d.slide a b x) := by
  refine stronglyMeasurable_of_tendsto atTop (f := fun n t => d.slide a b x (lower n t)) ?_ ?_
  · intro n
    let u (k : ℤ) := d.slide a b x (k/(n+1:ℝ))
    have hu : StronglyMeasurable u := by
      borelize H
      exact stronglyMeasurable_iff_measurable_separable.mpr
        ⟨measurable_of_countable _, (Set.countable_range u).isSeparable⟩
    exact hu.comp_measurable (show Measurable (fun t : ℝ => ⌊t*(n+1:ℝ)⌋) by fun_prop)
  rw [tendsto_pi_nhds]
  intro t
  refine Model.Acts.tendsto (fun _ => d.proj_acts _ _) (d.proj_acts _ _)
    zero_le_one (fun _ => norm_indicator_one_le _) (norm_indicator_one_le _) ?_
  intro u
  apply tendsto_const_nhds.congr'
  have he (v : ℝ) : ∀ᶠ n in atTop, (v + lower n t ≤ u ↔ v + t ≤ u) := by
    by_cases h : v + t ≤ u
    · exact Eventually.of_forall fun n => iff_of_true (by linarith [lower_le n t]) h
    filter_upwards [((lower_tendsto t).const_add v).eventually (lt_mem_nhds (not_le.mp h))]
      with n hn
    exact iff_of_false hn.not_ge h
  filter_upwards [he a, he b] with n ha hb
  simp only [Set.indicator, Set.mem_Ico, ← not_le, ha, hb]


theorem Model.integrable_slide (a b : ℝ) (x : H) (φ : ContDiffBump (0:ℝ)) :
    Integrable (fun s => φ.normed volume s • d.slide a b x s) := by
  refine (φ.integrable_normed.mul_const ‖x‖).mono'
    (φ.continuous_normed.stronglyMeasurable.smul (d.measurable_slide a b x)
      |>.aestronglyMeasurable) (ae_of_all _ fun s => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed s)]
  exact mul_le_mul_of_nonneg_left (d.norm_proj_le _ _) (φ.nonneg_normed s)

private theorem smooth_scalar (a b : ℝ) (φ : ContDiffBump (0:ℝ)) :
    ∃ g : ℝ → ℂ, Continuous g ∧ Integrable g ∧ ∀ u,
      (∫ s, (φ.normed volume s : ℂ) * (Set.Ico a b).indicator (1 : ℝ → ℂ) (u-s)) =
        ∫ s, g s * phase (s*u) := by
  let f := (Set.Ico a b).indicator (1 : ℝ → ℂ)
  have hc : HasCompactSupport f := by
    refine exists_compact_iff_hasCompactSupport.mp ⟨Set.Icc a b, isCompact_Icc, ?_⟩
    exact fun _ h => Set.indicator_of_notMem (fun hu => h (Set.Ico_subset_Icc_self hu)) _
  have hi : Integrable f := by
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (measure_Ico_lt_top.ne))
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have hd : ContDiff ℝ ∞ (φ.normed volume ⋆[L, volume] f) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left L φ.contDiff_normed hi.locallyIntegrable
  obtain ⟨g, hg, hi, he⟩ := smooth_phase_integral hd
    (φ.hasCompactSupport_normed.convolution _ hc)
  refine ⟨g, hg, hi, fun u => ?_⟩
  rw [← he]
  exact integral_congr_ae (ae_of_all _ fun _ => Complex.real_smul.symm)

theorem Model.phase_integrable (x : H) {g : ℝ → ℂ} (hg : Continuous g) (hi : Integrable g) :
    Integrable (fun s => g s • d.flow s x) := by
  refine (hi.norm.mul_const ‖x‖).mono'
    (hg.smul (d.flow_continuous x)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  simp only [norm_smul, Model.flow_norm, le_refl]

variable [CompleteSpace H] [∀ j, SFinite (d.μ j)]

theorem Model.smooth_eq (a b : ℝ) (φ : ContDiffBump (0:ℝ)) :
    ∃ g : ℝ → ℂ, Continuous g ∧ Integrable g ∧ ∀ x : H,
      (∫ s, φ.normed volume s • d.slide a b x s) = ∫ s, g s • d.flow s x := by
  obtain ⟨g, hg, hi, he⟩ := smooth_scalar a b φ
  refine ⟨g, hg, hi, fun x => ?_⟩
  refine d.integral_eq (x := x)
    (f := fun s u => (φ.normed volume s : ℂ) * (Set.Ico a b).indicator (1 : ℝ → ℂ) (u-s))
    ?_ (d.integrable_slide a b x φ) ?_ φ.integrable_normed ?_
    (fun s => (d.flow_acts s x).smul (g s)) (d.phase_integrable x hg hi)
    ?_ hi.norm ?_ he
  · intro s
    rw [← Complex.coe_smul]
    refine ((d.proj_acts _ _).smul _).congr ?_
    intro u
    simp only [Set.indicator, Set.mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add, Pi.one_apply]
  · exact ((Complex.continuous_ofReal.comp φ.continuous_normed).measurable.comp measurable_fst).mul
      ((measurable_one.indicator measurableSet_Ico).comp (measurable_snd.sub measurable_fst))
  · intro s u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed _)]
    exact mul_le_of_le_one_right (φ.nonneg_normed _) (norm_indicator_one_le _ _)
  · exact (hg.measurable.comp measurable_fst).mul
      (continuous_phase.measurable.comp (measurable_fst.mul measurable_snd))
  · intro s u; simp

end RieszBases.Cutoff
