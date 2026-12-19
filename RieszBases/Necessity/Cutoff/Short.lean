module

public import RieszBases.Necessity.Cutoff.Compression

@[expose] public section

/-!
# Short spectral intervals

The error is uniform in the position of the interval. We first choose a
finite mean depending only on the test and the tolerance. Each of its
finitely many shifts acts almost by a scalar on a short interval.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff.Test

variable {H J A X K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {p : CircleCut.Pairing X K} {ι : X →ₗ[ℂ] H} {d : Model H J A} (q : Test p ι d)

def Vanishes (x : ℕ → H) := ∀ t, Tendsto (fun n => q.L (d.flow t (x n))) atTop (𝓝 0)

variable {x : ℕ → H} {M : ℝ} (hb : ∀ n, x n ∈ ball p ι M) (hv : q.Vanishes x)

include hv in
theorem form_vanish (a : Mean) :
    Tendsto (fun n => q.form a (x n) (x n)) atTop (𝓝 0) := by
  refine Mean.tendsto_zero (v := fun n s => ⟪q.L (d.flow s (x n)), q.L (d.flow s (x n))⟫_ℂ)
    ?_ a
  intro t
  simpa using (hv t).inner (𝕜 := ℂ) (hv t)

include hb hv in
theorem B_vanish : Tendsto (fun n => q.B (x n) (x n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := ((Mean.rate.mul_const (M*M)).eventually
    (gt_mem_nhds (show (0:ℝ)*(M*M) < ε/2 by linarith))).exists
  filter_upwards [Metric.tendsto_nhds.mp (q.form_vanish hv (Mean.good q.v k)) (ε/2)
    (by linarith)] with n hn
  rw [dist_zero_right] at hn ⊢
  have he := q.approx_B k (hb n) (hb n)
  rw [norm_sub_rev] at he
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ _) (by linarith)

variable (hι : ∀ x, ‖ι x‖ ≤ gauge p x)


omit [InnerProductSpace ℂ H] in
private theorem sq_diff {v w : H} {C e : ℝ} (hv : ‖v‖ ≤ C) (hw : ‖w‖ ≤ C)
    (he : ‖v-w‖ ≤ e) : ‖v‖^2 ≤ ‖w‖^2 + 2*C*e := by
  have hh : ‖v‖ - ‖w‖ ≤ e := (norm_sub_norm_le v w).trans he
  have h := mul_le_mul hh (show ‖v‖ + ‖w‖ ≤ 2*C by linarith)
    (by positivity) ((norm_nonneg _).trans he)
  nlinarith only [h]

private theorem re_self (v : H) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm

theorem finite_mean_le (a : Mean) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ c : ℝ} {S : Set ℝ} (h : MeasurableSet S) (y : H),
      0 ≤ δ → (∀ b ∈ S, |b-c| ≤ δ) → ‖y‖ ≤ M →
      let z := d.proj h y
      ‖q.L z‖ ^ 2 ≤ (q.form a z z).re + C*δ := by
  induction a with
  | point t =>
    refine ⟨2*(‖q.L‖*M)* (‖q.L‖ * ((2 * Real.pi) * |t| * M)), by positivity, ?_⟩
    intro δ c S h y hδ hs hy
    let z := d.proj h y
    have hz : ‖z‖ ≤ M := (d.norm_proj_le h y).trans hy
    have h₁ : ‖q.L (phase (t*c) • z)‖ ≤ ‖q.L‖ * M := by
      rw [map_smul, norm_smul, phase_norm, one_mul]
      exact (q.L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    have h₂ : ‖q.L (d.flow t z)‖ ≤ ‖q.L‖ * M := by
      refine (q.L.le_opNorm _).trans ?_
      rw [Model.flow_norm]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    have h₃ : ‖q.L (phase (t*c) • z) - q.L (d.flow t z)‖ ≤
        ‖q.L‖ * (((2 * Real.pi) * |t| * δ) * M) := by
      rw [norm_sub_rev, ← map_sub]
      exact (q.L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((d.flow_proj_sub_le h hδ hs t y).trans (mul_le_mul_of_nonneg_left hy
          (by positivity))) (norm_nonneg _))
    have he := sq_diff h₁ h₂ h₃
    rw [map_smul, norm_smul, phase_norm, one_mul] at he
    change ‖q.L z‖ ^ 2 ≤ (⟪q.L (d.flow t z), q.L (d.flow t z)⟫_ℂ).re + _
    rw [re_self]
    exact he.trans_eq (by ring)
  | mid a b ha hb =>
    obtain ⟨C, hC, hc⟩ := ha
    obtain ⟨D, hD, hd⟩ := hb
    refine ⟨(C + D)/2, by positivity, ?_⟩
    intro δ c S h y hδ hs hy
    have he (z : H) : (q.form (.mid a b) z z).re =
        ((q.form a z z).re + (q.form b z z).re) / 2 := by
      rw [form, Mean.eval, smul_eq_mul, ← div_eq_inv_mul]
      norm_num [form]
    dsimp only
    rw [he]
    linarith [hc h y hδ hs hy, hd h y hδ hs hy]


include hb hv hι in
theorem short (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ {S : Set ℝ} (h : MeasurableSet S) {c : ℝ},
      (∀ b ∈ S, |b-c| ≤ δ) → d.proj h (x n) ∈ ball p ι (8*M) →
      (q.B (d.proj h (x n)) (d.proj h (x n))).re ≤ (q.B (x n) (x n)).re →
      ‖q.L (d.proj h (x n))‖ ≤ ε := by
  have hM := ball_nonneg (hb 0)
  have he : 0 < ε^2 / 3 := by positivity
  obtain ⟨k, hk⟩ := ((Mean.rate.mul_const (8*M*(8*M))).eventually
    (gt_mem_nhds (show (0:ℝ)*(8*M*(8*M)) < ε^2/3 by simpa using he))).exists
  obtain ⟨C, hC, hc⟩ := q.finite_mean_le (Mean.good q.v k) M hM
  let δ := (ε^2 / 3) / (C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : C*δ ≤ ε^2/3 := by
    have hh : (C+1)*δ = ε^2/3 := mul_div_cancel₀ _ (by positivity)
    linarith
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (q.B_vanish hb hv) _ he] with n hn
  intro S h c hs hz heq
  let z := d.proj h (x n)
  have h₁ := hc h _ hδ.le hs (ball_norm hι (hb n))
  have h₂ := q.approx_B k hz hz
  have h₃ : (q.form (Mean.good q.v k) z z - q.B z z).re < ε^2/3 :=
    (Complex.re_le_norm _).trans_lt (h₂.trans_lt hk)
  rw [Complex.sub_re] at h₃
  rw [dist_zero_right] at hn
  have h₄ := (Complex.re_le_norm _).trans_lt hn
  apply le_of_sq_le_sq _ hε.le
  change (q.B z z).re ≤ _ at heq
  dsimp only at h₁
  unfold z at h₃ heq
  linarith

variable (o : Orbit p ι d)

include hb hv hι o in
theorem short_Ico (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ a b : ℝ, a ≤ b → b-a ≤ δ →
      ‖q.L (d.proj (measurableSet_Ico (a := a) (b := b)) (x n))‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := q.short hb hv hι ε hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with n hn
  intro a b hab hl
  refine hn _ (c := a) ?_ (o.cutoff_Ico hab _ (hb n)) (q.compress_Ico o (hb n) hab)
  intro t ht
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact (sub_le_sub_right ht.2.le a).trans hl

include hb hv hι o in
theorem singleton_vanish (a : ℝ) :
    Tendsto (fun n => q.L (d.proj (measurableSet_singleton a) (x n))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := q.short hb hv hι (ε/2) (by linarith)
  filter_upwards [h] with n hn
  rw [dist_zero_right]
  refine lt_of_le_of_lt (hn _ (c := a) ?_ (o.cutoff_singleton _ _ (hb n))
    (q.compress_singleton o (hb n) a)) (by linarith)
  intro t ht
  rw [Set.mem_singleton_iff.mp ht, sub_self, abs_zero]
  exact hδ.le

end RieszBases.Cutoff.Test
