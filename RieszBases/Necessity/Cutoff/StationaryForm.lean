module

public import RieszBases.Necessity.Cutoff.Average
public import RieszBases.Necessity.Cutoff.Flow

@[expose] public section

/-!
# The limit form of a stationary test

A weak limit of finite averaged forms is only used through its scalar
matrix coefficients. On each closed gauge ball we prove a uniform
estimate for the difference between the limit and a fixed finite mean.
-/

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

open CircleCut

variable {H J A X K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

structure Test (p : Pairing X K) (ι : X →ₗ[ℂ] H) (d : Model H J A) where
  L : H →L[ℂ] H
  v : ℝ → K
  stat : ∀ s t u, ⟪v (s+u), v (t+u)⟫_ℂ = ⟪v s, v t⟫_ℂ
  link : ∀ s x y, ⟪v s, p.op y x⟫_ℂ =
    ⟪L (d.flow s (ι x)), L (d.flow s (ι y))⟫_ℂ

theorem hyperlimit {f : ℕ → ℂ} {C : ℝ} (h : ∀ n, ‖f n‖ ≤ C) :
    Tendsto f (hyperfilter ℕ) (𝓝 (limUnder (hyperfilter ℕ) f)) := by
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds
    ((hyperfilter ℕ).map f) (by
      apply le_principal_iff.mpr
      change ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ∈ Metric.closedBall (0:ℂ) C
      exact Eventually.of_forall fun n => by simpa [Metric.mem_closedBall] using h n)
  exact tendsto_nhds_limUnder ⟨z, hz⟩

namespace Test

variable {p : Pairing X K} {ι : X →ₗ[ℂ] H} {d : Model H J A} (q : Test p ι d)

def form (a : Mean) (x y : H) : ℂ :=
  a.eval (fun s => ⟪q.L (d.flow s x), q.L (d.flow s y)⟫_ℂ)

theorem form_bound (a : Mean) (x y : H) :
    ‖q.form a x y‖ ≤ (‖q.L‖ * ‖x‖) * (‖q.L‖ * ‖y‖) := by
  refine Mean.norm_le (fun t => ?_) _
  refine (norm_inner_le_norm _ _).trans ?_
  simpa only [Model.flow_norm] using mul_le_mul (q.L.le_opNorm (d.flow t x))
    (q.L.le_opNorm (d.flow t y)) (norm_nonneg _) (by positivity)

theorem form_nonneg (a : Mean) (x : H) : 0 ≤ (q.form a x x).re := by
  exact Mean.nonneg_re (fun _ => by
    change 0 ≤ RCLike.re (K := ℂ) ⟪_, _⟫_ℂ
    rw [← norm_sq_eq_re_inner]
    positivity) _

theorem form_shift (a : Mean) (u : ℝ) (x y : H) :
    q.form a (d.flow u x) (d.flow u y) = q.form (a.shift u) x y := by
  simp only [form, Mean.shift_eval, Model.flow_add]

theorem form_link (a : Mean) (x y : X) :
    q.form a (ι x) (ι y) = ⟪a.eval q.v, p.op y x⟫_ℂ := by
  simp only [form, Mean.inner_left, q.link]


theorem form_continuous (a : Mean) : Continuous (fun z : H × H => q.form a z.1 z.2) := by
  unfold form
  induction a with
  | point s => simp only [Mean.eval]; fun_prop
  | mid a b ha hb => simp only [Mean.eval]; exact (ha.add hb).const_smul ((2:ℂ)⁻¹)

private theorem extend_bound {f : H × H → ℝ} (hf : Continuous f) {C : ℝ} {M N : ℝ}
    (h : ∀ u v, gauge p u ≤ M → gauge p v ≤ N → f (ι u, ι v) ≤ C)
    {x y : H} (hx : x ∈ ball p ι M) (hy : y ∈ ball p ι N) : f (x,y) ≤ C := by
  have hc : IsClosed {z | f z ≤ C} := isClosed_le hf continuous_const
  have hxy : (x,y) ∈ closure ((ι '' {z | gauge p z ≤ M}) ×ˢ (ι '' {z | gauge p z ≤ N})) := by
    rw [closure_prod_eq]; exact ⟨hx, hy⟩
  apply hc.closure_subset_iff.mpr _ hxy
  rintro ⟨x₀, y₀⟩ ⟨⟨u, hu, he⟩, ⟨v, hv, he'⟩⟩
  change ι u = x₀ at he
  change ι v = y₀ at he'
  subst x₀ y₀
  exact h u v hu hv

theorem form_sub_bound (a b : Mean) {x y : H} {M N : ℝ} (hx : x ∈ ball p ι M)
    (hy : y ∈ ball p ι N) :
    ‖q.form a x y - q.form b x y‖ ≤ ‖a.eval q.v - b.eval q.v‖ * (N * M) := by
  refine extend_bound (f := fun z => ‖q.form a z.1 z.2 - q.form b z.1 z.2‖)
    ((q.form_continuous a).sub (q.form_continuous b)).norm ?_ hx hy
  intro u v hu hv
  rw [q.form_link, q.form_link, ← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((mixed p v u).trans (mul_le_mul hv hu (gauge_nonneg p u)
      ((gauge_nonneg p v).trans hv))) (norm_nonneg _))

def B (x y : H) := limUnder (hyperfilter ℕ) (fun n => q.form (Mean.good q.v n) x y)

theorem form_tendsto (x y : H) : Tendsto (fun n => q.form (Mean.good q.v n) x y)
    (hyperfilter ℕ) (𝓝 (q.B x y)) :=
  hyperlimit fun _ => q.form_bound _ _ _

theorem B_bound (x y : H) : ‖q.B x y‖ ≤ (‖q.L‖ * ‖x‖) * (‖q.L‖ * ‖y‖) :=
  le_of_tendsto (q.form_tendsto x y).norm (Eventually.of_forall fun _ => q.form_bound _ _ _)

theorem B_nonneg (x : H) : 0 ≤ (q.B x x).re :=
  ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (q.form_tendsto x x)) (Eventually.of_forall fun _ => q.form_nonneg _ _)

theorem B_sub_left (x y z : H) : q.B (x-y) z = q.B x z - q.B y z := by
  refine tendsto_nhds_unique (q.form_tendsto _ _) (((q.form_tendsto x z).sub
    (q.form_tendsto y z)).congr fun n => ?_)
  simp only [form, map_sub, inner_sub_left, Mean.sub]

theorem B_sub_right (x y z : H) : q.B x (y-z) = q.B x y - q.B x z := by
  refine tendsto_nhds_unique (q.form_tendsto _ _) (((q.form_tendsto x y).sub
    (q.form_tendsto x z)).congr fun n => ?_)
  simp only [form, map_sub, inner_sub_right, Mean.sub]

theorem B_smul_left (c : ℂ) (x y : H) : q.B (c • x) y = conj c * q.B x y := by
  refine tendsto_nhds_unique (q.form_tendsto _ _) (((q.form_tendsto x y).const_mul
    (conj c)).congr fun n => ?_)
  simp only [form, map_smul, inner_smul_left, ← smul_eq_mul, Mean.smul]

theorem B_smul_right (c : ℂ) (x y : H) : q.B x (c • y) = c * q.B x y := by
  refine tendsto_nhds_unique (q.form_tendsto _ _) (((q.form_tendsto x y).const_mul c).congr
    fun n => ?_)
  simp only [form, map_smul, inner_smul_right, ← smul_eq_mul, Mean.smul]


theorem B_tendsto_left {x : ℕ → H} {z : H} (hx : Tendsto x atTop (𝓝 z)) (y : H) :
    Tendsto (fun n => q.B (x n) y) atTop (𝓝 (q.B z y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← B_sub_left]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => q.B_bound (x n - z) y) ?_
  simpa using (((hx.sub_const z).norm.const_mul ‖q.L‖).mul_const (‖q.L‖ * ‖y‖))

theorem B_tendsto_right (x : H) {y : ℕ → H} {z : H} (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => q.B x (y n)) atTop (𝓝 (q.B x z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← B_sub_right]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => q.B_bound x (y n - z)) ?_
  simpa using (((hy.sub_const z).norm.const_mul ‖q.L‖).const_mul (‖q.L‖ * ‖x‖))

theorem approx_B (n : ℕ) {x y : H} {M N : ℝ} (hx : x ∈ ball p ι M) (hy : y ∈ ball p ι N) :
    ‖q.form (Mean.good q.v n) x y - q.B x y‖ ≤
      Real.sqrt (4 * (1 / (n+1:ℝ))) * (N*M) := by
  refine le_of_tendsto ((q.form_tendsto x y).const_sub _).norm ?_
  filter_upwards [(eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop] with m hm
  exact (q.form_sub_bound _ _ hx hy).trans <|
    mul_le_mul_of_nonneg_right (Mean.norm_sub_good _ n m hm)
      (mul_nonneg (ball_nonneg hy) (ball_nonneg hx))

theorem B_invariant (u : ℝ) {x y : H} {M N : ℝ} (hx : x ∈ ball p ι M)
    (hy : y ∈ ball p ι N) : q.B (d.flow u x) (d.flow u y) = q.B x y := by
  have he : ‖q.B (d.flow u x) (d.flow u y) - q.B x y‖ ≤ 0 := by
    have hr := Mean.rate.mul_const (N*M)
    rw [zero_mul] at hr
    refine le_of_tendsto_of_tendsto'
      (((q.form_tendsto _ _).sub (q.form_tendsto _ _)).norm)
      (hr.mono_left Nat.hyperfilter_le_atTop) ?_
    intro n
    rw [form_shift]
    exact (q.form_sub_bound _ _ hx hy).trans <|
      mul_le_mul_of_nonneg_right (Mean.norm_shift_good q.stat _ _)
        (mul_nonneg (ball_nonneg hy) (ball_nonneg hx))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

end Test

end RieszBases.Cutoff
