module

public import RieszBases.Necessity.Cutoff.Short
public import RieszBases.Necessity.Cutoff.Smooth

@[expose] public section

/-!
# Preservation of relative nullity by bounded intervals

The smooth average is a Fourier integral and tends to zero after each
test. Replacing it by a fixed projection costs only the two shifted
endpoint intervals, controlled by the uniform short interval estimate.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff.Test

variable {H J A X K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {p : CircleCut.Pairing X K} {ι : X →ₗ[ℂ] H} {d : Model H J A} (q : Test p ι d)

private theorem slide_error {δ ε : ℝ} {a b : ℝ} (hab : a ≤ b) {y : H}
    (h : ∀ c v : ℝ, c ≤ v → v-c ≤ δ →
      ‖q.L (d.proj (measurableSet_Ico (a := c) (b := v)) y)‖ ≤ ε)
    {t : ℝ} (ht : |t| ≤ δ) :
    ‖q.L (d.proj (measurableSet_Ico (a := a) (b := b)) y) - q.L (d.slide a b y t)‖ ≤ 2*ε := by
  have he (c : ℝ) :
      ‖q.L (d.proj (measurableSet_Ici (a := c)) y) -
        q.L (d.proj (measurableSet_Ici (a := c+t)) y)‖ ≤ ε := by
    rw [abs_le] at ht
    rcases le_total c (c+t) with hct | hct
    · rw [← map_sub, ← proj_Ico hct]
      exact h _ _ hct (by linarith)
    rw [norm_sub_rev, ← map_sub, ← proj_Ico hct]
    exact h _ _ hct (by linarith)
  rw [Model.slide, proj_Ico hab, proj_Ico (add_le_add_left hab t), map_sub, map_sub,
    sub_sub_sub_comm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (he _) (he _))

variable [CompleteSpace H] [∀ j, SFinite (d.μ j)]

private theorem smooth_error {ε : ℝ} {a b : ℝ} (hab : a ≤ b) {y : H}
    (φ : ContDiffBump (0:ℝ))
    (h : ∀ c v : ℝ, c ≤ v → v-c ≤ φ.rOut →
      ‖q.L (d.proj (measurableSet_Ico (a := c) (b := v)) y)‖ ≤ ε) :
    ‖q.L (d.proj (measurableSet_Ico (a := a) (b := b)) y) -
      q.L (∫ s, φ.normed volume s • d.slide a b y s)‖ ≤ 2*ε := by
  let z := d.proj (measurableSet_Ico (a := a) (b := b)) y
  let L := q.L.restrictScalars ℝ
  have hi := d.integrable_slide a b y φ
  have hi' : Integrable (fun s => φ.normed volume s • q.L z) :=
    φ.integrable_normed.smul_const _
  change ‖q.L z - L _‖ ≤ _
  rw [← L.integral_comp_comm hi, ← φ.integral_normed_smul volume (q.L z),
    ← integral_sub hi' (L.integrable_comp hi)]
  have he : (∫ s, φ.normed volume s * (2*ε)) = 2*ε := by
    rw [integral_mul_const, φ.integral_normed, one_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (integral_mono (hi'.sub (L.integrable_comp hi)).norm
    (φ.integrable_normed.mul_const _) ?_) he.le
  intro s
  change ‖φ.normed volume s • L z - L (φ.normed volume s • d.slide a b y s)‖ ≤ _
  rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed s)]
  by_cases hs : φ.normed volume s = 0
  · simp [hs]
  have hs' : s ∈ Function.support (φ.normed volume) := hs
  rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hs'
  exact mul_le_mul_of_nonneg_left (q.slide_error hab h hs'.le) (φ.nonneg_normed _)


variable {x : ℕ → H} {M : ℝ} (hb : ∀ n, x n ∈ ball p ι M) (hv : q.Vanishes x)
  (hι : ∀ x, ‖ι x‖ ≤ gauge p x)

include hb hv hι

theorem smooth_vanish (a b : ℝ) (φ : ContDiffBump (0:ℝ)) :
    Tendsto (fun n => q.L (∫ s, φ.normed volume s • d.slide a b (x n) s)) atTop (𝓝 0) := by
  obtain ⟨g, hg, hi, he⟩ := d.smooth_eq a b φ
  have hh (n : ℕ) : q.L (∫ s, φ.normed volume s • d.slide a b (x n) s) =
      ∫ s, g s • q.L (d.flow s (x n)) := by
    rw [he, ← q.L.integral_comp_comm (d.phase_integrable (x n) hg hi)]
    simp_rw [map_smul]
  simp_rw [hh]
  have h : Tendsto (fun n => ∫ s, g s • q.L (d.flow s (x n))) atTop (𝓝 (∫ _s : ℝ, (0:H))) := by
    refine tendsto_integral_of_dominated_convergence (fun s => ‖g s‖ * (‖q.L‖ * M))
      (fun n => (hg.smul (q.L.continuous.comp (d.flow_continuous (x n)))).aestronglyMeasurable)
      (hi.norm.mul_const _) ?_ ?_
    · intro n
      refine ae_of_all _ fun s => ?_
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ((q.L.le_opNorm _).trans ?_) (norm_nonneg _)
      rw [Model.flow_norm]
      exact mul_le_mul_of_nonneg_left (ball_norm hι (hb n)) (norm_nonneg _)
    · exact ae_of_all _ fun s => by simpa using (hv s).const_smul (g s)
  simpa only [integral_zero] using h

variable (o : Orbit p ι d)
include o

theorem Ico_vanish {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n => q.L (d.proj (measurableSet_Ico (a := a) (b := b)) (x n)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := q.short_Ico hb hv hι o (ε/4) (by linarith)
  let φ : ContDiffBump (0:ℝ) := ⟨δ/2, δ, half_pos hδ, half_lt_self hδ⟩
  filter_upwards [h, Metric.tendsto_nhds.mp (q.smooth_vanish hb hv hι a b φ)
    (ε/2) (by linarith)] with n hn hm
  rw [dist_zero_right] at hm ⊢
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ _)
    ((add_lt_add_of_le_of_lt (q.smooth_error hab φ hn) hm).trans_le (by linarith))

end RieszBases.Cutoff.Test
