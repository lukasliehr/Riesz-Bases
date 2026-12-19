module

public import RieszBases.Necessity.Cutoff.Grid
public import RieszBases.Spectral.Calculus

@[expose] public section

/-!
# Scalar multipliers in the suspended spectral coordinates

This file uses a possibly repeated direct sum of L² spaces. We record
multiplication as an a.e. relation so the intermediate finite sums never
require choices of representatives.
-/

open Filter Topology MeasureTheory Finset
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

structure Model (H J A : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace A] where
  μ : J → Measure A
  b : J → A → ℝ
  V : H ≃ₗᵢ[ℂ] lp (fun j => Lp ℂ 2 (μ j)) 2
  meas : ∀ j, Measurable (b j)

namespace Model

variable {H J A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] (d : Model H J A)

def Acts (x y : H) (f : ℝ → ℂ) : Prop :=
  ∀ j, (d.V y j : A → ℂ) =ᵐ[d.μ j] fun a => f (d.b j a) * (d.V x j) a

variable {d} {x y z : H} {f g : ℝ → ℂ}

theorem Acts.unique (h : d.Acts x y f) (h' : d.Acts x z f) : y = z := by
  apply d.V.injective
  ext j : 2
  exact Lp.ext ((h j).trans (h' j).symm)

theorem Acts.congr (h : d.Acts x y f) (he : ∀ t, f t = g t) : d.Acts x y g := by
  rwa [← funext he]

theorem Acts.self (x : H) : d.Acts x x (fun _ => 1) := by
  intro j
  simp

theorem Acts.zero (x : H) : d.Acts x 0 (fun _ => 0) := by
  intro j
  simpa [Pi.zero_def] using Lp.coeFn_zero ℂ 2 (d.μ j)

theorem Acts.smul (c : ℂ) (h : d.Acts x y f) :
    d.Acts x (c • y) (fun t => c * f t) := by
  intro j
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply]
  filter_upwards [Lp.coeFn_smul c (d.V y j), h j] with a ha hb
  simp only [ha, Pi.smul_apply, hb, smul_eq_mul, mul_assoc]


theorem Acts.add (h : d.Acts x y f) (h' : d.Acts x z g) :
    d.Acts x (y+z) (fun t => f t + g t) := by
  intro j
  rw [map_add, lp.coeFn_add, Pi.add_apply]
  filter_upwards [Lp.coeFn_add (d.V y j) (d.V z j), h j, h' j] with a ha hb hc
  simp only [ha, Pi.add_apply, hb, hc, add_mul]

theorem Acts.sub (h : d.Acts x y f) (h' : d.Acts x z g) :
    d.Acts x (y-z) (fun t => f t - g t) := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem Acts.sum {ι : Type*} (I : Finset ι) {v : ι → H} {F : ι → ℝ → ℂ}
    (h : ∀ i ∈ I, d.Acts x (v i) (F i)) :
    d.Acts x (∑ i ∈ I, v i) (fun t => ∑ i ∈ I, F i t) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Acts.zero (d := d) x)
  | @insert a I ha ih =>
    simp_rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Acts.mul (h : d.Acts y z f) (h' : d.Acts x y g) :
    d.Acts x z (fun t => f t * g t) := by
  intro j
  filter_upwards [h j, h' j] with a ha hb
  simp only [ha, hb, mul_assoc]

theorem Acts.norm_le (h : d.Acts x y f) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C) :
    ‖y‖ ≤ C * ‖x‖ := by
  rw [← d.V.norm_map x, ← d.V.norm_map y]
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun I => ?_
  have hsum := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2:ℝ≥0∞).toReal) (d.V x) I
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum ⊢
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← Real.norm_of_nonneg hC, ← norm_smul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [h j, Lp.coeFn_smul C (d.V x j)] with a ha hb
  rw [ha, hb, Pi.smul_apply, norm_smul, norm_mul, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)

theorem norm_sq_sum (d : Model H J A) (v : H) :
    HasSum (fun j => ‖d.V v j‖ ^ 2) (‖v‖ ^ 2) := by
  simpa [Real.rpow_two] using lp.hasSum_norm (p := 2) (by norm_num) (d.V v)

theorem Acts.norm_sq (h : d.Acts x y f) (j : J) :
    ‖d.V y j‖ ^ 2 = ∫ a, ‖f (d.b j a)‖ ^ 2 * ‖(d.V x j) a‖ ^ 2 ∂ d.μ j := by
  rw [L2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [h j] with a ha
  rw [ha, norm_mul, mul_pow]


/-- Dominated convergence first in each cyclic summand and then in their sum. -/
theorem Acts.tendsto_zero {y : ℕ → H} {f : ℕ → ℝ → ℂ}
    (hy : ∀ n, d.Acts x (y n) (f n)) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n t, ‖f n t‖ ≤ C) (ht : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  let a (n : ℕ) (j : J) := ‖d.V (y n) j‖ ^ 2
  have ha (j : J) : Tendsto (fun n => a n j) atTop (𝓝 0) := by
    have e : ∀ᵐ t ∂d.μ j, ∀ n,
        (d.V (y n) j) t = f n (d.b j t) * (d.V x j) t :=
      ae_all_iff.mpr fun n => hy n j
    have he : Tendsto (fun n => ∫ t, ‖(d.V (y n) j) t‖ ^ 2 ∂ d.μ j) atTop
        (𝓝 (∫ _t, (0:ℝ) ∂ d.μ j)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun t => C^2 * ‖(d.V x j) t‖ ^ 2)
        (fun n => (integrable_norm_sq_Lp _).aestronglyMeasurable)
        ((integrable_norm_sq_Lp _).const_mul _) ?_ ?_
      · intro n
        filter_upwards [e] with t he
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), he, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf n _) _) (sq_nonneg _)
      · filter_upwards [e] with t he
        simp_rw [he]
        simpa using (((ht (d.b j t)).mul_const ((d.V x j) t)).norm.pow 2)
    simpa only [a, L2_norm_sq_eq_integral, integral_zero] using he
  have hb (n : ℕ) (j : J) : ‖a n j‖ ≤ C^2 * ‖d.V x j‖ ^ 2 := by
    unfold a
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← Real.norm_of_nonneg hC, ← norm_smul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hy n j, Lp.coeFn_smul C (d.V x j)] with t h₁ h₂
    rw [h₁, h₂, Pi.smul_apply, norm_smul, norm_mul, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hf n _) (norm_nonneg _)
  have he : Tendsto (fun n => ∑' j, a n j) atTop (𝓝 (∑' _j : J, (0:ℝ))) :=
    tendsto_tsum_of_dominated_convergence ((d.norm_sq_sum x).summable.mul_left (C^2)) ha
      (Eventually.of_forall hb)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs : Tendsto (fun n => ‖y n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [a, (d.norm_sq_sum _).tsum_eq, tsum_zero] using he
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hs.sqrt

theorem Acts.tendsto {y : ℕ → H} {f : ℕ → ℝ → ℂ}
    (hy : ∀ n, d.Acts x (y n) (f n)) (hz : d.Acts x z g)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n t, ‖f n t‖ ≤ C) (hg : ∀ t, ‖g t‖ ≤ C)
    (ht : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    Tendsto y atTop (𝓝 z) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine Acts.tendsto_zero (fun n => (hy n).sub hz) (add_nonneg hC hC)
    (fun n t => (norm_sub_le _ _).trans (add_le_add (hf n t) (hg t))) ?_
  intro t
  simpa using (ht t).sub_const (g t)


variable (d)

/-- Bounded measurable multipliers always act on the direct sum. -/
theorem exists_mul (hf : Measurable f) (h : ∀ t, ‖f t‖ ≤ 1) (x : H) :
    ∃ y : H, d.Acts x y f := by
  let F (j : J) := mulL2 (d.μ j) (fun a => f (d.b j a)) (hf.comp (d.meas j)) 1
    (fun a => h _) (d.V x j)
  have he (j : J) : (F j : A → ℂ) =ᵐ[d.μ j] fun a => f (d.b j a) * (d.V x j) a :=
    coeFn_mulL2 _ _ _ _ _ _
  have hb (j : J) : ‖F j‖ ≤ ‖d.V x j‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [he j] with t ht
    rw [ht, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h _)
  have hl : Memℓp F 2 := by
    refine memℓp_gen' (C := ‖d.V x‖ ^ (2 : ℝ≥0∞).toReal) fun I =>
      le_trans ?_ (lp.sum_rpow_le_norm_rpow (by norm_num) _ I)
    exact sum_le_sum fun j _ => Real.rpow_le_rpow (norm_nonneg _) (hb j) (by norm_num)
  refine ⟨d.V.symm ⟨F, hl⟩, ?_⟩
  intro j
  rw [d.V.apply_symm_apply]
  exact he j

def mult (hf : Measurable f) (h : ∀ t, ‖f t‖ ≤ 1) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => (d.exists_mul hf h x).choose
      map_add' := by
        intro x y
        apply Model.Acts.unique (d.exists_mul hf h (x+y)).choose_spec
        intro j
        simp only [map_add, lp.coeFn_add, Pi.add_apply]
        filter_upwards [Lp.coeFn_add (d.V x j) (d.V y j),
          Lp.coeFn_add (d.V (d.exists_mul hf h x).choose j) (d.V (d.exists_mul hf h y).choose j),
          (d.exists_mul hf h x).choose_spec j, (d.exists_mul hf h y).choose_spec j] with a ha hb hc hd
        rw [ha, hb, Pi.add_apply, Pi.add_apply, hc, hd, mul_add]
      map_smul' := by
        intro c x
        apply Model.Acts.unique (d.exists_mul hf h (c • x)).choose_spec
        intro j
        simp only [RingHom.id_apply, map_smul, lp.coeFn_smul, Pi.smul_apply]
        filter_upwards [Lp.coeFn_smul c (d.V x j),
          Lp.coeFn_smul c (d.V (d.exists_mul hf h x).choose j),
          (d.exists_mul hf h x).choose_spec j] with a ha hb hc
        rw [ha, hb, Pi.smul_apply, Pi.smul_apply, hc, smul_eq_mul, smul_eq_mul]
        ring }
    1 fun x => (d.exists_mul hf h x).choose_spec.norm_le zero_le_one h

theorem mult_acts (hf : Measurable f) (h : ∀ t, ‖f t‖ ≤ 1) (x : H) :
    d.Acts x (d.mult hf h x) f :=
  (d.exists_mul hf h x).choose_spec

def proj {S : Set ℝ} (h : MeasurableSet S) : H →L[ℂ] H :=
  d.mult (measurable_one.indicator h) (norm_indicator_one_le _)

theorem proj_acts {S : Set ℝ} (h : MeasurableSet S) (x : H) :
    d.Acts x (d.proj h x) (S.indicator 1) :=
  d.mult_acts _ _ _

end Model

end RieszBases.Cutoff
