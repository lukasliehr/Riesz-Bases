module

public import Mathlib

@[expose] public section

/-!
# An endpoint moment bound for folding intervals

For at least two arcs the 2L distinct endpoints zᵢ on the unit circle,
with opposite signs on starts and ends, have a positive power sum of
modulus greater than two. A finite square average in two indices avoids
the limiting case L = 2 in the usual proof.
-/

open Finset
open scoped ComplexConjugate

namespace RieszBases.Nazarov

variable {ι : Type*} [Fintype ι] (z : ι → ℂ) (c : ι → ℝ)

noncomputable def moment (p q : ℕ) : ℂ :=
  ∑ i, (c i : ℂ) * (z i ^ p * conj (z i ^ q))

private theorem unit_cancel (w : ℂ) (h : ‖w‖ = 1) (q : ℕ) :
    w ^ q * conj (w ^ q) = 1 := by
  rw [Complex.mul_conj', norm_pow, h, one_pow, Complex.ofReal_one, one_pow]

theorem moment_sub (hz : ∀ i, ‖z i‖ = 1) {p q : ℕ} (h : q ≤ p) :
    moment z c p q = ∑ i, (c i : ℂ) * z i ^ (p - q) := by
  refine sum_congr rfl fun i _ => ?_
  have hpow : z i ^ p = z i ^ (p-q) * z i ^ q := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [hpow, mul_assoc (z i ^ (p-q)), unit_cancel _ (hz i), mul_one]

theorem moment_swap (p q : ℕ) : moment z c q p = conj (moment z c p q) := by
  unfold moment
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, mul_comm (z i ^ q)]

private theorem swap_squares {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → α → β → β → ℂ) :
    ∑ p ∈ s, ∑ q ∈ s, ∑ i ∈ t, ∑ j ∈ t, f p q i j =
      ∑ i ∈ t, ∑ j ∈ t, ∑ p ∈ s, ∑ q ∈ s, f p q i j := by
  calc
    _ = ∑ a ∈ s ×ˢ s, ∑ b ∈ t ×ˢ t, f a.1 a.2 b.1 b.2 := by simp_rw [sum_product]
    _ = _ := by rw [sum_comm]; simp_rw [sum_product]

/-- Exchange the two summations in the fourth degree expression. -/
theorem square_average (N : ℕ) :
    ∑ p ∈ range N, ∑ q ∈ range N, ‖moment z c p q‖ ^ 2 =
      ∑ i, ∑ j, c i * c j * ‖∑ p ∈ range N, (z i * conj (z j)) ^ p‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [moment, map_sum, sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [swap_squares]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, mul_pow, map_pow]
  ring

private noncomputable def cost (i j : ι) : ℝ := (2 / ‖z i * conj (z j) - 1‖) ^ 2

omit [Fintype ι] in
private theorem geom_bound (hz : ∀ i, ‖z i‖ = 1) (hi : Function.Injective z)
    (N : ℕ) {i j : ι} (h : i ≠ j) :
    ‖∑ p ∈ range N, (z i * conj (z j)) ^ p‖ ^ 2 ≤ cost z i j := by
  have hn : z i * conj (z j) ≠ 1 := by
    intro he
    have hu : z j * conj (z j) = 1 := by simpa using unit_cancel _ (hz j) 1
    have hne : conj (z j) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hu
      exact zero_ne_one hu
    exact h (hi (mul_right_cancel₀ hne (he.trans hu.symm)))
  rw [geom_sum_eq hn, norm_div]
  refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ (norm_nonneg _)) 2
  calc
    _ ≤ ‖(z i * conj (z j)) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow, hz]; norm_num

private theorem lower [DecidableEq ι] (hz : ∀ i, ‖z i‖ = 1) (hi : Function.Injective z)
    (hc : ∀ i, |c i| = 1) (N : ℕ) :
    Fintype.card ι * (N : ℝ)^2 - ∑ i, ∑ j, cost z i j ≤
      ∑ i, ∑ j, c i * c j * ‖∑ p ∈ range N, (z i * conj (z j)) ^ p‖ ^ 2 := by
  have hl (i j : ι) : (if i = j then (N : ℝ)^2 else 0) - cost z i j ≤
      c i * c j * ‖∑ p ∈ range N, (z i * conj (z j)) ^ p‖ ^ 2 := by
    by_cases h : i = j
    · subst j
      have h1 : z i * conj (z i) = 1 := by simpa using unit_cancel _ (hz i) 1
      have h2 : c i * c i = 1 := by rw [← sq, ← sq_abs, hc, one_pow]
      simpa [h1, h2] using sub_le_self ((N : ℝ)^2) (show 0 ≤ cost z i i from sq_nonneg _)
    · rw [ite_eq_right h, zero_sub]
      have h1 : -1 ≤ c i * c j := by
        simpa [abs_mul, hc] using neg_abs_le (c i * c j)
      have h2 := geom_bound z hz hi N h
      apply (neg_le_neg h2).trans
      simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖∑ p ∈ range N, (z i * conj (z j)) ^ p‖)
  have hs := Finset.sum_le_sum (s := univ) fun i _ =>
    Finset.sum_le_sum (s := univ) fun j _ => hl i j
  simpa [sum_sub_distrib] using hs

private theorem upper (hz : ∀ i, ‖z i‖ = 1) (hs : ∑ i, c i = 0)
    (hb : ∀ m : ℕ, 0 < m → ‖∑ i, (c i : ℂ) * z i ^ m‖ ≤ 2) (N : ℕ) :
    ∑ p ∈ range N, ∑ q ∈ range N, ‖moment z c p q‖ ^ 2 ≤ (N : ℝ) * (N * 4 - 4) := by
  have he (p q : ℕ) : ‖moment z c p q‖ ^ 2 ≤ 4 - (if p = q then 4 else 0) := by
    rcases lt_trichotomy p q with h | rfl | h
    · rw [ite_eq_right h.ne, sub_zero, moment_swap z c q p, Complex.norm_conj, moment_sub _ _ hz h.le]
      nlinarith [hb (q-p) (by omega), norm_nonneg (∑ i, (c i : ℂ) * z i ^ (q-p))]
    · rw [moment_sub _ _ hz le_rfl]
      simp [← Complex.ofReal_sum, hs]
    · rw [ite_eq_right h.ne', sub_zero, moment_sub _ _ hz h.le]
      nlinarith [hb (p-q) (by omega), norm_nonneg (∑ i, (c i : ℂ) * z i ^ (p-q))]
  calc
    _ ≤ ∑ _p ∈ range N, ((N : ℝ) * 4 - 4) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have := Finset.sum_le_sum (s := range N) fun q _ => he p q
      simpa [sum_sub_distrib, hp] using this
    _ = _ := by simp [mul_sub]

/-- A strictly large moment, including the critical four-endpoint case. -/
theorem exists_large_moment (hz : ∀ i, ‖z i‖ = 1) (hi : Function.Injective z)
    (hc : ∀ i, |c i| = 1) (hs : ∑ i, c i = 0) (hn : 4 ≤ Fintype.card ι) :
    ∃ m : ℕ, 0 < m ∧ 2 < ‖∑ i, (c i : ℂ) * z i ^ m‖ := by
  classical
  by_contra! h
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ i, ∑ j, cost z i j)
  have he := upper z c hz hs h N
  rw [square_average] at he
  have hL := (lower z c hz hi hc N).trans he
  have h4 : 4 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (N : ℝ)), Nat.cast_nonneg (α := ℝ) N]

open MeasureTheory

/-- Layer-cake argument for projections of signed points. -/
theorem projection_bound (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (hs : ∑ i, c i = 0)
    (hb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (∑ i, if t ≤ x i then c i else 0) ≤ 1) :
    ∑ i, c i * x i ≤ 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  let f := fun i => (Set.Icc (-1 : ℝ) (x i)).indicator (fun _ => c i)
  have hi (i : ι) : Integrable (f i) μ :=
    (integrable_const _).indicator measurableSet_Icc
  have he (i : ι) : ∫ t, f i t ∂μ = c i * x i + c i := by
    have hu := abs_le.mp (hx i)
    unfold f μ
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc le_rfl hu.2), setIntegral_const,
      Real.volume_real_Icc_of_le hu.1, smul_eq_mul]
    ring
  have hm : ∀ᵐ t ∂μ, ∑ i, f i t ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    simpa [f, Set.indicator, ht.1] using hb t ht
  have h := integral_mono_ae (integrable_finsetSum _ fun i _ => hi i) (integrable_const 1) hm
  rw [integral_finsetSum _ fun i _ => hi i] at h
  simp_rw [he] at h
  rw [Finset.sum_add_distrib, hs, add_zero] at h
  have hu : ∫ _ : ℝ, (1 : ℝ) ∂μ = 2 := by
    unfold μ
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  exact h.trans_eq hu

/-- A fold with a circular cap containing strictly more than one excess
positive endpoint. Alternating endpoint lists cannot have such a cap. -/
theorem exists_unbalanced_cap (hz : ∀ i, ‖z i‖ = 1) (hi : Function.Injective z)
    (hc : ∀ i, |c i| = 1) (hs : ∑ i, c i = 0) (hn : 4 ≤ Fintype.card ι) :
    ∃ (m : ℕ) (u : ℂ) (t : ℝ), 0 < m ∧ ‖u‖ = 1 ∧ t ∈ Set.Icc (-1 : ℝ) 1 ∧
      1 < ∑ i, if t ≤ (u * z i ^ m).re then c i else 0 := by
  obtain ⟨m, hm, h⟩ := exists_large_moment z c hz hi hc hs hn
  let A := ∑ i, (c i : ℂ) * z i ^ m
  have h2 : 2 < ‖A‖ := h
  have hp : 0 < ‖A‖ := by linarith
  let u := conj A / (‖A‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [show u = conj A / (‖A‖ : ℂ) from rfl, norm_div, Complex.norm_conj,
      Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne']
  have huA : u * A = (‖A‖ : ℂ) := by
    have hne : (‖A‖ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold u
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj', sq, mul_div_cancel_right₀ _ hne]
  have he : ∑ i, c i * (u * z i ^ m).re = ‖A‖ := by
    have hsum : ∑ i, (c i : ℂ) * (u * z i ^ m) = (‖A‖ : ℂ) := by
      rw [← huA]
      conv_rhs => unfold A
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] using congrArg Complex.re hsum
  have hx : ∀ i, |(u * z i ^ m).re| ≤ 1 := by
    intro i
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_pow, hu, hz, one_pow, one_mul])
  by_contra! hcon
  have hb := projection_bound c (fun i => (u * z i ^ m).re) hx hs (fun t ht => hcon m u t hm hu ht)
  exact (not_le_of_gt h2) (he ▸ hb)

end RieszBases.Nazarov
