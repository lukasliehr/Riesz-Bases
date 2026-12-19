module

public import RieszBases.Toolkit.Families
public import RieszBases.RieszFamily

@[expose] public section

/-!
# Paley–Wiener stability

We perturb the frequencies of a family of exponentials one coordinate at a time. For a single
coordinate the difference `e_{λ + δ eⱼ} - e_λ = e_λ (exp(2πiδxⱼ) - 1)` is expanded in the power
series of `exp`, which decouples the dependence on the index; summing the series with Fatou's lemma
for `eLpNorm` gives the estimate `(exp(2πaε) - 1) · B`.
-/

open MeasureTheory Filter Topology Finset Complex Submodule
open scoped InnerProductSpace ComplexConjugate ENNReal Nat Real

namespace RieszBases

local notation "E^" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {ι : Type*}

/-- `exp z - 1 = ∑ₙ z^(n+1)/(n+1)!`. -/
theorem hasSum_exp_sub_one (z : ℂ) :
    HasSum (fun n : ℕ => z ^ (n + 1) / ((n + 1)! : ℂ)) (Complex.exp z - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z
  rw [← Complex.exp_eq_exp_ℂ] at h
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simpa using h1

/-- The real version: `exp t - 1 = ∑ₙ t^(n+1)/(n+1)!`. -/
theorem hasSum_real_exp_sub_one (t : ℝ) :
    HasSum (fun n : ℕ => t ^ (n + 1) / ((n + 1)! : ℝ)) (Real.exp t - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t
  rw [← Real.exp_eq_exp_ℝ] at h
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simpa using h1

/-- **One coordinate.** If the functions `g i` have upper bound `B` (in `eLpNorm`) on `μ`, which is
concentrated on `|xⱼ| ≤ a`, then multiplying `g i` by `exp(2πi δᵢ xⱼ) - 1` with `|δᵢ| ≤ ε` gives a
family with upper bound `(exp(2πaε) - 1) B`. -/
theorem eLpNorm_perturb_coord (μ : Measure (E^d)) (j : Fin d) {a ε B : ℝ} (ha : 0 ≤ a)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hbox : ∀ᵐ x ∂μ, |x j| ≤ a)
    (g : ι → (E^d) → ℂ) (hg : ∀ i, AEStronglyMeasurable (g i) μ) (S : Finset ι)
    (hU : ∀ c : ι → ℂ, eLpNorm (fun x => ∑ i ∈ S, c i * g i x) 2 μ ≤
      ENNReal.ofReal (B * Real.sqrt (∑ i ∈ S, ‖c i‖ ^ 2)))
    (δ : ι → ℝ) (hδ : ∀ i ∈ S, |δ i| ≤ ε) (c : ι → ℂ) :
    eLpNorm (fun x => ∑ i ∈ S, c i * g i x * (Complex.exp (2 * π * I * δ i * x j) - 1)) 2 μ ≤
      ENNReal.ofReal ((Real.exp (2 * π * a * ε) - 1) * B *
        Real.sqrt (∑ i ∈ S, ‖c i‖ ^ 2)) := by
  set C := ∑ i ∈ S, ‖c i‖ ^ 2 with hC
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => sq_nonneg _
  -- the coefficient functions of the series
  set G : ℕ → (E^d) → ℂ := fun n x => ∑ i ∈ S, (c i * (δ i : ℂ) ^ (n + 1)) * g i x with hGdef
  set F : ℕ → (E^d) → ℂ := fun n x =>
    (2 * π * I * x j) ^ (n + 1) / ((n + 1)! : ℂ) * G n x with hFdef
  set D : (E^d) → ℂ := fun x =>
    ∑ i ∈ S, c i * g i x * (Complex.exp (2 * π * I * δ i * x j) - 1) with hDdef
  have hcoord : Continuous fun x : E^d => x j := by fun_prop
  have hGm : ∀ n, AEStronglyMeasurable (G n) μ := fun n =>
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hg i).const_mul _
  have hFm : ∀ n, AEStronglyMeasurable (F n) μ := fun n =>
    (((continuous_const.mul (Complex.continuous_ofReal.comp hcoord)).pow _).div_const
      _).aestronglyMeasurable.mul (hGm n)
  have hDm : AEStronglyMeasurable D μ := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine ((hg i).const_mul _).mul ?_
    exact (((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp hcoord))).sub continuous_const)).aestronglyMeasurable
  -- pointwise expansion
  have hsum : ∀ x, HasSum (fun n => F n x) (D x) := by
    intro x
    have h := hasSum_sum (s := S) fun i _ =>
      ((hasSum_exp_sub_one (2 * π * I * δ i * x j)).mul_left (c i * g i x))
    convert h using 1
    funext n
    simp only [hFdef, hGdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    ring
  -- bound for each term
  have hGbound : ∀ n, eLpNorm (G n) 2 μ ≤ ENNReal.ofReal (B * (ε ^ (n + 1) * Real.sqrt C)) := by
    intro n
    refine (hU fun i => c i * (δ i : ℂ) ^ (n + 1)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ hB
    rw [show ε ^ (n + 1) * Real.sqrt C = Real.sqrt ((ε ^ (n + 1)) ^ 2 * C) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hε _)]]
    refine Real.sqrt_le_sqrt ?_
    rw [hC, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := pow_le_pow_left₀ (pow_nonneg (abs_nonneg (δ i)) (n + 1))
      (pow_le_pow_left₀ (abs_nonneg _) (hδ i hi) (n + 1)) 2
    calc ‖c i * (δ i : ℂ) ^ (n + 1)‖ ^ 2 = (|δ i| ^ (n + 1)) ^ 2 * ‖c i‖ ^ 2 := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring
      _ ≤ (ε ^ (n + 1)) ^ 2 * ‖c i‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hFbound : ∀ n, eLpNorm (F n) 2 μ ≤
      ENNReal.ofReal ((2 * π * a * ε) ^ (n + 1) / ((n + 1)! : ℝ) * B * Real.sqrt C) := by
    intro n
    have hae : ∀ᵐ x ∂μ, ‖F n x‖ ≤ (2 * π * a) ^ (n + 1) / ((n + 1)! : ℝ) * ‖G n x‖ := by
      filter_upwards [hbox] with x hx
      simp only [hFdef]
      rw [norm_mul, norm_div, norm_pow]
      have h1 : ‖(2 * π * I * x j : ℂ)‖ ≤ 2 * π * a := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
        simp only [Complex.norm_ofNat]
        nlinarith [Real.pi_pos]
      have h2 : ‖(((n + 1)! : ℕ) : ℂ)‖ = ((n + 1)! : ℝ) := by
        rw [Complex.norm_natCast]
      rw [h2]
      gcongr
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hFm n) hae 2).trans ?_
    calc ENNReal.ofReal ((2 * π * a) ^ (n + 1) / ((n + 1)! : ℝ)) * eLpNorm (G n) 2 μ
        ≤ ENNReal.ofReal ((2 * π * a) ^ (n + 1) / ((n + 1)! : ℝ)) *
            ENNReal.ofReal (B * (ε ^ (n + 1) * Real.sqrt C)) := by gcongr; exact hGbound n
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow]
        ring
  -- the real series
  set t : ℕ → ℝ := fun n => (2 * π * a * ε) ^ (n + 1) / ((n + 1)! : ℝ) * B * Real.sqrt C
    with htdef
  have ht0 : ∀ n, 0 ≤ t n := fun n => by positivity
  have htsum : HasSum t ((Real.exp (2 * π * a * ε) - 1) * B * Real.sqrt C) := by
    have := ((hasSum_real_exp_sub_one (2 * π * a * ε)).mul_right B).mul_right (Real.sqrt C)
    simpa [htdef] using this
  -- partial sums
  set P : ℕ → (E^d) → ℂ := fun N x => ∑ n ∈ range N, F n x with hPdef
  have hPm : ∀ N, AEStronglyMeasurable (P N) μ := fun N =>
    Finset.aestronglyMeasurable_fun_sum _ fun n _ => hFm n
  have hPlim : ∀ᵐ x ∂μ, Tendsto (fun N => P N x) atTop (𝓝 (D x)) :=
    ae_of_all _ fun x => (hsum x).tendsto_sum_nat
  have hPbound : ∀ N, eLpNorm (P N) 2 μ ≤
      ENNReal.ofReal ((Real.exp (2 * π * a * ε) - 1) * B * Real.sqrt C) := by
    intro N
    have h1 : P N = ∑ n ∈ range N, F n := by
      funext x; simp [hPdef, Finset.sum_apply]
    rw [h1]
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    refine (Finset.sum_le_sum fun n _ => hFbound n).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => ht0 n]
    exact ENNReal.ofReal_le_ofReal (sum_le_hasSum _ (fun n _ => ht0 n) htsum)
  calc eLpNorm D 2 μ ≤ atTop.liminf fun N => eLpNorm (P N) 2 μ :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hPm D hDm hPlim
    _ ≤ _ := Filter.liminf_le_of_frequently_le' (Frequently.of_forall hPbound)

/-! ### Several coordinates -/

/-- Coordinatewise interpolation: the first `k` coordinates from `ζ`, the others from `ξ`. -/
def interpFreq (ξ ζ : E^d) (k : ℕ) : E^d :=
  WithLp.toLp 2 (fun j : Fin d => if (j : ℕ) < k then ζ j else ξ j)

theorem interpFreq_zero (ξ ζ : E^d) : interpFreq ξ ζ 0 = ξ := by
  ext j; simp [interpFreq]

theorem interpFreq_self_d (ξ ζ : E^d) : interpFreq ξ ζ d = ζ := by
  ext j; simp [interpFreq]

theorem interpFreq_succ (ξ ζ : E^d) {k : ℕ} (hk : k < d) :
    interpFreq ξ ζ (k + 1) =
      interpFreq ξ ζ k + EuclideanSpace.single ⟨k, hk⟩ (ζ ⟨k, hk⟩ - ξ ⟨k, hk⟩) := by
  ext j
  simp only [interpFreq, PiLp.add_apply, PiLp.single_apply, PiLp.toLp_apply]
  by_cases hj : (j : ℕ) < k
  · have hne : j ≠ ⟨k, hk⟩ := fun h => by rw [h] at hj; exact lt_irrefl _ hj
    simp [hj, Nat.lt_succ_of_lt hj, hne]
  · by_cases hjk : (j : ℕ) = k
    · have hj' : j = ⟨k, hk⟩ := Fin.ext hjk
      subst hj'
      simp
    · have h1 : ¬ (j : ℕ) < k + 1 := by omega
      have hne : j ≠ ⟨k, hk⟩ := fun h => hjk (by rw [h])
      simp [hj, h1, hne]

theorem e_interpFreq_succ (ξ ζ x : E^d) {k : ℕ} (hk : k < d) :
    e (interpFreq ξ ζ (k + 1)) x = e (interpFreq ξ ζ k) x *
      Complex.exp (2 * π * I * ((ζ ⟨k, hk⟩ - ξ ⟨k, hk⟩ : ℝ) : ℂ) * ((x ⟨k, hk⟩ : ℝ) : ℂ)) := by
  rw [interpFreq_succ ξ ζ hk, e_add_left]
  congr 1
  simp only [e, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial]
  congr 1
  push_cast
  ring

/-- **Several coordinates.** Perturbing all frequencies by at most `ε` in every coordinate changes
the exponential family by an operator of norm at most `(exp(2πaε)^d - 1) B`. -/
theorem eLpNorm_perturb (μ : Measure (E^d)) {a ε B : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hbox : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ a) (ξ ζ : ι → E^d) (hζ : ∀ i j, |ζ i j - ξ i j| ≤ ε)
    (S : Finset ι)
    (hU : ∀ c : ι → ℂ, eLpNorm (fun x => ∑ i ∈ S, c i * e (ξ i) x) 2 μ ≤
      ENNReal.ofReal (B * Real.sqrt (∑ i ∈ S, ‖c i‖ ^ 2))) (c : ι → ℂ) :
    eLpNorm (fun x => ∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)) 2 μ ≤
      ENNReal.ofReal ((Real.exp (2 * π * a * ε) ^ d - 1) * B *
        Real.sqrt (∑ i ∈ S, ‖c i‖ ^ 2)) := by
  set r := Real.exp (2 * π * a * ε) with hr
  have hr1 : 1 ≤ r := Real.one_le_exp (by positivity)
  have key : ∀ k ≤ d, ∀ c : ι → ℂ,
      eLpNorm (fun x => ∑ i ∈ S, c i * (e (interpFreq (ξ i) (ζ i) k) x - e (ξ i) x)) 2 μ ≤
        ENNReal.ofReal ((r ^ k - 1) * B * Real.sqrt (∑ i ∈ S, ‖c i‖ ^ 2)) ∧
      eLpNorm (fun x => ∑ i ∈ S, c i * e (interpFreq (ξ i) (ζ i) k) x) 2 μ ≤
        ENNReal.ofReal (r ^ k * B * Real.sqrt (∑ i ∈ S, ‖c i‖ ^ 2)) := by
    intro k
    induction k with
    | zero =>
      intro _ c
      simp only [interpFreq_zero, sub_self, mul_zero, Finset.sum_const_zero, pow_zero, one_mul]
      exact ⟨by simp, hU c⟩
    | succ k ih =>
      intro hk c
      have hkd : k < d := hk
      have ih' := fun c => ih (Nat.le_of_succ_le hk) c
      set C := ∑ i ∈ S, ‖c i‖ ^ 2
      have hC0 : 0 ≤ C := sum_nonneg fun i _ => sq_nonneg _
      set j : Fin d := ⟨k, hkd⟩
      set g : ι → (E^d) → ℂ := fun i => e (interpFreq (ξ i) (ζ i) k)
      have hpert := eLpNorm_perturb_coord μ j ha hε (by positivity : 0 ≤ r ^ k * B)
        (hbox.mono fun x hx => hx j) g (fun i => (continuous_e _).aestronglyMeasurable) S
        (fun c => (ih' c).2) (fun i => ζ i j - ξ i j) (fun i _ => hζ i j) c
      -- the new family is `g · exp(...)`
      have hsplit : ∀ x, ∑ i ∈ S, c i * e (interpFreq (ξ i) (ζ i) (k + 1)) x =
          ∑ i ∈ S, c i * g i x + ∑ i ∈ S, c i * g i x *
            (Complex.exp (2 * π * I * ((ζ i j - ξ i j : ℝ) : ℂ) * ((x j : ℝ) : ℂ)) - 1) := by
        intro x
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e_interpFreq_succ _ _ _ hkd]
        ring
      have hsplit2 : ∀ x, ∑ i ∈ S, c i * (e (interpFreq (ξ i) (ζ i) (k + 1)) x - e (ξ i) x) =
          ∑ i ∈ S, c i * (g i x - e (ξ i) x) + ∑ i ∈ S, c i * g i x *
            (Complex.exp (2 * π * I * ((ζ i j - ξ i j : ℝ) : ℂ) * ((x j : ℝ) : ℂ)) - 1) := by
        intro x
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e_interpFreq_succ _ _ _ hkd]
        ring
      have hpow : r ^ (k + 1) = r ^ k + (r - 1) * r ^ k := by ring
      have hrk : 0 ≤ r ^ k - 1 := sub_nonneg.2 (one_le_pow₀ hr1)
      have hr0 : 0 ≤ r - 1 := sub_nonneg.2 hr1
      constructor
      · calc eLpNorm (fun x => ∑ i ∈ S, c i *
              (e (interpFreq (ξ i) (ζ i) (k + 1)) x - e (ξ i) x)) 2 μ
            = eLpNorm ((fun x => ∑ i ∈ S, c i * (g i x - e (ξ i) x)) + fun x =>
                ∑ i ∈ S, c i * g i x *
                  (Complex.exp (2 * π * I * ((ζ i j - ξ i j : ℝ) : ℂ) * ((x j : ℝ) : ℂ)) - 1))
                2 μ := by
              congr 1; funext x; exact hsplit2 x
          _ ≤ _ := eLpNorm_add_le (by norm_num)
          _ ≤ ENNReal.ofReal ((r ^ k - 1) * B * Real.sqrt C) +
                ENNReal.ofReal ((r - 1) * (r ^ k * B) * Real.sqrt C) :=
              add_le_add (ih' c).1 hpert
          _ = _ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      · calc eLpNorm (fun x => ∑ i ∈ S, c i * e (interpFreq (ξ i) (ζ i) (k + 1)) x) 2 μ
            = eLpNorm ((fun x => ∑ i ∈ S, c i * g i x) + fun x => ∑ i ∈ S, c i * g i x *
                (Complex.exp (2 * π * I * ((ζ i j - ξ i j : ℝ) : ℂ) * ((x j : ℝ) : ℂ)) - 1))
                2 μ := by
              congr 1; funext x; exact hsplit x
          _ ≤ _ := eLpNorm_add_le (by norm_num)
          _ ≤ ENNReal.ofReal (r ^ k * B * Real.sqrt C) +
                ENNReal.ofReal ((r - 1) * (r ^ k * B) * Real.sqrt C) :=
              add_le_add (ih' c).2 hpert
          _ = _ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
  have h := (key d le_rfl c).1
  simpa only [interpFreq_self_d] using h

/-! ### From `eLpNorm` to integrals and to Riesz families -/

section Conversion

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem eLpNorm_two_eq_ofReal_sqrt {f : X → ℂ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  rw [Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  norm_num

theorem integral_norm_sq_nonneg (f : X → ℂ) : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
  integral_nonneg fun _ => sq_nonneg _

theorem sqrt_integral_le_of_eLpNorm_le {f : X → ℂ} (hf : MemLp f 2 μ) {t : ℝ} (ht : 0 ≤ t)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal t) : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ t := by
  rw [eLpNorm_two_eq_ofReal_sqrt hf] at h
  exact (ENNReal.ofReal_le_ofReal_iff ht).1 h

theorem eLpNorm_le_of_integral_le {f : X → ℂ} (hf : MemLp f 2 μ) {t : ℝ}
    (h : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ t ^ 2) : eLpNorm f 2 μ ≤ ENNReal.ofReal |t| := by
  rw [eLpNorm_two_eq_ofReal_sqrt hf]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

theorem memLp_of_norm_le_one [IsFiniteMeasure μ] {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (h1 : ∀ x, ‖f x‖ ≤ 1) : MemLp f 2 μ :=
  MemLp.of_bound hf 1 (ae_of_all _ h1)

end Conversion

theorem memLp_e (μ : Measure (E^d)) [IsFiniteMeasure μ] (ξ : E^d) : MemLp (e ξ) 2 μ :=
  memLp_of_norm_le_one (continuous_e ξ).aestronglyMeasurable fun x => (norm_e ξ x).le

theorem memLp_sum_e (μ : Measure (E^d)) [IsFiniteMeasure μ] (S : Finset ι) (c : ι → ℂ)
    (ξ : ι → E^d) : MemLp (fun x => ∑ i ∈ S, c i * e (ξ i) x) 2 μ := by
  have : (fun x => ∑ i ∈ S, c i * e (ξ i) x) = ∑ i ∈ S, fun x => c i * e (ξ i) x := by
    funext x; simp [Finset.sum_apply]
  rw [this]
  exact memLp_finsetSum' S fun i _ => (memLp_e μ (ξ i)).const_mul (c i)

theorem memLp_sum_e_sub (μ : Measure (E^d)) [IsFiniteMeasure μ] (S : Finset ι) (c : ι → ℂ)
    (ξ ζ : ι → E^d) : MemLp (fun x => ∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)) 2 μ := by
  have : (fun x => ∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)) =
      (fun x => ∑ i ∈ S, c i * e (ζ i) x) - fun x => ∑ i ∈ S, c i * e (ξ i) x := by
    funext x; simp [Finset.sum_sub_distrib, mul_sub]
  rw [this]
  exact (memLp_sum_e μ S c ζ).sub (memLp_sum_e μ S c ξ)

/-- **Paley–Wiener stability** (Theorem `thm:pw`): if `e ∘ ξ` is a Riesz basis of `L²(μ)` with
bounds `α, β`, `μ` lives on the cube `|xⱼ| ≤ a`, and `ζ` is a perturbation of `ξ` by at most `ε`
in every coordinate with `(exp(2πaε)^d - 1) √β < √α`, then `e ∘ ζ` is a Riesz basis and `ζ` is
injective. -/
theorem isRieszFamily_perturb {μ : Measure (E^d)} [IsFiniteMeasure μ] {a ε α β : ℝ}
    (ha : 0 ≤ a) (hε : 0 ≤ ε) (hbox : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ a) {ξ : ι → E^d}
    (hRB : IsRieszFamily μ (fun i => e (ξ i))) (hα : 0 < α) (hαβ : α ≤ β)
    (hb : RieszBounds μ (fun i => e (ξ i)) α β)
    (hθ : (Real.exp (2 * π * a * ε) ^ d - 1) * Real.sqrt β < Real.sqrt α)
    (ζ : ι → E^d) (hζ : ∀ i j, |ζ i j - ξ i j| ≤ ε) :
    IsRieszFamily μ (fun i => e (ζ i)) ∧ Function.Injective ζ := by
  have hβ : 0 ≤ β := hα.le.trans hαβ
  set θ := Real.exp (2 * π * a * ε) ^ d - 1 with hθdef
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (one_le_pow₀ (Real.one_le_exp (by positivity)))
  -- upper bound of `e ∘ ξ` in `eLpNorm` form
  have hU : ∀ (S : Finset ι) (c : ι → ℂ), eLpNorm (fun x => ∑ i ∈ S, c i * e (ξ i) x) 2 μ ≤
      ENNReal.ofReal (Real.sqrt β * Real.sqrt (∑ i ∈ S, ‖c i‖ ^ 2)) := by
    intro S c
    rw [eLpNorm_two_eq_ofReal_sqrt (memLp_sum_e μ S c ξ), ← Real.sqrt_mul hβ]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hb S c).2)
  -- the difference estimate
  have hdiff : ∀ (S : Finset ι) (c : ι → ℂ),
      Real.sqrt (∫ x, ‖∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)‖ ^ 2 ∂μ) ≤
        θ * Real.sqrt β * Real.sqrt (∑ i ∈ S, ‖c i‖ ^ 2) := fun S c =>
    sqrt_integral_le_of_eLpNorm_le (memLp_sum_e_sub μ S c ξ ζ) (by positivity)
      (eLpNorm_perturb μ ha hε (Real.sqrt_nonneg β) hbox ξ ζ hζ S (hU S) c)
  -- triangle inequalities for the square roots of the integrals
  have htri : ∀ (S : Finset ι) (c : ι → ℂ),
      Real.sqrt (∫ x, ‖∑ i ∈ S, c i * e (ζ i) x‖ ^ 2 ∂μ) ≤
          Real.sqrt (∫ x, ‖∑ i ∈ S, c i * e (ξ i) x‖ ^ 2 ∂μ) +
            Real.sqrt (∫ x, ‖∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)‖ ^ 2 ∂μ) ∧
        Real.sqrt (∫ x, ‖∑ i ∈ S, c i * e (ξ i) x‖ ^ 2 ∂μ) ≤
          Real.sqrt (∫ x, ‖∑ i ∈ S, c i * e (ζ i) x‖ ^ 2 ∂μ) +
            Real.sqrt (∫ x, ‖∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)‖ ^ 2 ∂μ) := by
    intro S c
    have hA := memLp_sum_e μ S c ξ
    have hA' := memLp_sum_e μ S c ζ
    have hD := memLp_sum_e_sub μ S c ξ ζ
    have e1 : (fun x => ∑ i ∈ S, c i * e (ζ i) x) =
        (fun x => ∑ i ∈ S, c i * e (ξ i) x) + fun x => ∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x) := by
      funext x; simp [mul_sub]
    have e2 : (fun x => ∑ i ∈ S, c i * e (ξ i) x) =
        (fun x => ∑ i ∈ S, c i * e (ζ i) x) + fun x =>
          -∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x) := by
      funext x; simp [mul_sub, Finset.sum_sub_distrib]
    have hnegD : MemLp (fun x => -∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)) 2 μ := hD.neg
    have hnorm_neg : ∫ x, ‖-∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)‖ ^ 2 ∂μ =
        ∫ x, ‖∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)‖ ^ 2 ∂μ := by simp_rw [norm_neg]
    constructor
    · have h := eLpNorm_add_le (μ := μ) (p := 2)
        (f := fun x => ∑ i ∈ S, c i * e (ξ i) x)
        (g := fun x => ∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)) (by norm_num)
      rw [← e1, eLpNorm_two_eq_ofReal_sqrt hA', eLpNorm_two_eq_ofReal_sqrt hA,
        eLpNorm_two_eq_ofReal_sqrt hD, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
    · have h := eLpNorm_add_le (μ := μ) (p := 2)
        (f := fun x => ∑ i ∈ S, c i * e (ζ i) x)
        (g := fun x => -∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)) (by norm_num)
      rw [← e2, eLpNorm_two_eq_ofReal_sqrt hA, eLpNorm_two_eq_ofReal_sqrt hA',
        eLpNorm_two_eq_ofReal_sqrt hnegD, hnorm_neg, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  -- new Riesz bounds
  set α' := (Real.sqrt α - θ * Real.sqrt β) ^ 2 with hα'def
  set β' := (Real.sqrt β + θ * Real.sqrt β) ^ 2 with hβ'def
  have hgap : 0 < Real.sqrt α - θ * Real.sqrt β := by linarith
  have hb' : RieszBounds μ (fun i => e (ζ i)) α' β' := by
    intro S c
    set C := ∑ i ∈ S, ‖c i‖ ^ 2
    have hC0 : 0 ≤ C := sum_nonneg fun i _ => sq_nonneg _
    have hA := hb S c
    have hlowA : Real.sqrt α * Real.sqrt C ≤ Real.sqrt (∫ x, ‖∑ i ∈ S, c i * e (ξ i) x‖ ^ 2 ∂μ) := by
      rw [← Real.sqrt_mul hα.le]; exact Real.sqrt_le_sqrt hA.1
    have hupA : Real.sqrt (∫ x, ‖∑ i ∈ S, c i * e (ξ i) x‖ ^ 2 ∂μ) ≤ Real.sqrt β * Real.sqrt C := by
      rw [← Real.sqrt_mul hβ]; exact Real.sqrt_le_sqrt hA.2
    have hD := hdiff S c
    obtain ⟨t1, t2⟩ := htri S c
    have hI0 := integral_norm_sq_nonneg (μ := μ) fun x => ∑ i ∈ S, c i * e (ζ i) x
    constructor
    · have hlow : (Real.sqrt α - θ * Real.sqrt β) * Real.sqrt C ≤
          Real.sqrt (∫ x, ‖∑ i ∈ S, c i * e (ζ i) x‖ ^ 2 ∂μ) := by nlinarith
      have := pow_le_pow_left₀ (by positivity) hlow 2
      rw [mul_pow, Real.sq_sqrt hC0, Real.sq_sqrt hI0] at this
      simpa [α'] using this
    · have hup : Real.sqrt (∫ x, ‖∑ i ∈ S, c i * e (ζ i) x‖ ^ 2 ∂μ) ≤
          (Real.sqrt β + θ * Real.sqrt β) * Real.sqrt C := by nlinarith
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hup 2
      rw [mul_pow, Real.sq_sqrt hC0, Real.sq_sqrt hI0] at this
      simpa [β'] using this
  have hα'pos : 0 < α' := by positivity
  have hα'β' : α' ≤ β' := by
    have h1 : Real.sqrt α ≤ Real.sqrt β := Real.sqrt_le_sqrt hαβ
    exact pow_le_pow_left₀ hgap.le (by nlinarith [Real.sqrt_nonneg β]) 2
  -- injectivity from the lower bound
  have hinj : Function.Injective ζ := by
    classical
    intro i i' h
    by_contra hne
    have := (hb' {i, i'} (fun k => if k = i then 1 else if k = i' then -1 else 0)).1
    simp [Finset.sum_pair hne, Ne.symm hne, h] at this
    linarith
  refine ⟨⟨hRB.countable, fun i => memLp_e μ (ζ i), ?_, α', β', hα'pos, hα'β', hb'⟩, hinj⟩
  -- completeness, via the Hilbert space toolkit in `L²(μ)`
  set E : ι → Lp ℂ 2 μ := fun i => (memLp_e μ (ξ i)).toLp (e (ξ i)) with hEdef
  set E' : ι → Lp ℂ 2 μ := fun i => (memLp_e μ (ζ i)).toLp (e (ζ i)) with hE'def
  have hE : ∀ i, E i =ᵐ[μ] e (ξ i) := fun i => (memLp_e μ (ξ i)).coeFn_toLp
  have hE' : ∀ i, E' i =ᵐ[μ] e (ζ i) := fun i => (memLp_e μ (ζ i)).coeFn_toLp
  have hUpE : UpperRiesz E β := fun S c => by
    rw [norm_sum_smul_sq E _ hE S c]; exact (hb S c).2
  have hLowE : LowerRiesz E α := fun S c => by
    rw [norm_sum_smul_sq E _ hE S c]; exact (hb S c).1
  have hdense : Dense (span ℂ (Set.range E) : Set (Lp ℂ 2 μ)) :=
    (dense_span_iff_isCompleteIn E _ hE).2 hRB.complete
  set Dif : ι → Lp ℂ 2 μ := fun i => E' i - E i with hDifdef
  have hDif : ∀ i, Dif i =ᵐ[μ] fun x => e (ζ i) x - e (ξ i) x := fun i => by
    filter_upwards [Lp.coeFn_sub (E' i) (E i), hE i, hE' i] with x h1 h2 h3
    rw [hDifdef, h1, Pi.sub_apply, h2, h3]
  have hUpD : UpperRiesz Dif ((θ * Real.sqrt β) ^ 2) := fun S c => by
    rw [norm_sum_smul_sq Dif (fun i x => e (ζ i) x - e (ξ i) x) hDif S c]
    have h := hdiff S c
    have hI0 := integral_norm_sq_nonneg (μ := μ) fun x => ∑ i ∈ S, c i * (e (ζ i) x - e (ξ i) x)
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt hI0] at h2
    calc _ ≤ (θ * Real.sqrt β * Real.sqrt (∑ i ∈ S, ‖c i‖ ^ 2)) ^ 2 := h2
      _ = (θ * Real.sqrt β) ^ 2 * ∑ i ∈ S, ‖c i‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
  have hdense' : Dense (span ℂ (Set.range E') : Set (Lp ℂ 2 μ)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro x hx
    have h0 : ∀ i, ⟪E' i, x⟫_ℂ = 0 := fun i =>
      Submodule.inner_right_of_mem_orthogonal (subset_span (Set.mem_range_self i)) hx
    have hEq : ∀ i, ‖⟪E i, x⟫_ℂ‖ ^ 2 = ‖⟪Dif i, x⟫_ℂ‖ ^ 2 := fun i => by
      rw [hDifdef]; simp only [inner_sub_left, h0 i, zero_sub, norm_neg]
    have hfr := frame_lower hα hLowE hβ hUpE hdense x
    have hbd := tsum_inner_sq_le (sq_nonneg _) hUpD x
    simp_rw [hEq] at hfr
    have hlt : (θ * Real.sqrt β) ^ 2 < α := by
      have := pow_lt_pow_left₀ hθ (by positivity : 0 ≤ θ * Real.sqrt β) two_ne_zero
      rwa [Real.sq_sqrt hα.le] at this
    have hxx : ‖x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x‖, hfr.trans hbd]
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg x])
  exact (dense_span_iff_isCompleteIn E' _ hE').1 hdense'

end RieszBases
