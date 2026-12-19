module

public import RieszBases.Necessity.Cutoff.Grid

@[expose] public section

/-!
# Scalar convergence of the sampled cutoff

At grid size m = 8(n+1)^3 the step is 1/(n+1). The total squared
Fourier mass outside the desired half of the grid is bounded by the
geometric series estimate, uniformly in the frequency index.
-/

open Filter Topology Finset
open scoped ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

theorem phase_lower_half {x : ℝ} (h : |x| ≤ 1/2) : 4 * |x| ≤ ‖phase x - 1‖ := by
  have hp := Real.pi_pos
  have hx : |x * (2 * Real.pi)| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith
  have hc := Real.cos_le_one_sub_mul_cos_sq hx
  have ht : 2 / Real.pi ^ 2 * (x * (2 * Real.pi)) ^ 2 = 8*x^2 := by
    field_simp
    ring
  rw [ht] at hc
  have he : (phase x).re = Real.cos (x*(2*Real.pi)) := by
    simp [phase, Complex.exp_re]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, sq_abs, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  have hsq := Complex.sq_norm (phase x)
  rw [phase_norm, Complex.normSq_apply] at hsq
  nlinarith

theorem phase_lower {x : ℝ} (h : |x| ≤ 3/4) : |x| ≤ ‖phase x - 1‖ := by
  rw [abs_le] at h
  have hi : phase 1 = 1 := by simpa using phase_int 1
  by_cases hp : 1/2 < x
  · have hb := phase_lower_half (x := x-1) (by rw [abs_le]; constructor <;> linarith)
    rw [phase_sub, hi, map_one, mul_one, abs_of_neg (by linarith : x-1 < 0)] at hb
    rw [abs_of_pos (by linarith : 0 < x)]
    linarith
  by_cases hn : x < -(1/2)
  · have hb := phase_lower_half (x := x+1) (by rw [abs_le]; constructor <;> linarith)
    rw [phase_add, hi, mul_one, abs_of_pos (by linarith : 0 < x+1)] at hb
    rw [abs_of_neg (by linarith : x < 0)]
    linarith
  exact le_trans (by linarith [abs_nonneg x] : |x| ≤ 4 * |x|)
    (phase_lower_half (by rw [abs_le]; constructor <;> linarith))


theorem dir_le {x : ℝ} (h : |x| ≤ 3/4) {a : ℝ} (ha : 0 < a) (hx : a ≤ |x|) (m : ℕ) :
    ‖dir m x‖ ≤ 2 / a := by
  apply (le_div_iff₀ ha).mpr
  calc
    _ ≤ ‖dir m x‖ * ‖phase x - 1‖ := mul_le_mul_of_nonneg_left (hx.trans (phase_lower h))
      (norm_nonneg _)
    _ = ‖phase (m * x) - 1‖ := by rw [← norm_mul, dir_geom]
    _ ≤ _ := by simpa [one_add_one_eq_two] using norm_sub_le (phase (m*x)) 1

def gap (N k : ℕ) (x : ℝ) : ℝ := x - (k - 4*(N:ℝ)) / ↑(8*N:ℕ)

theorem mass {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ∑ k ∈ range (8*N), ‖dir (8*N) (gap N k x)‖ ^ 2 = (↑(8*N:ℕ):ℝ)^2 := by
  have hn := dir_parseval (show 0 < 8*N by positivity) le_rfl (-x - 4*(N:ℝ)/↑(8*N:ℕ))
  rw [sq]
  refine Eq.trans (sum_congr rfl fun k _ => ?_) hn
  have h : gap N k x = -(-x-4*(N:ℝ)/↑(8*N:ℕ) + k/↑(8*N:ℕ)) := by unfold gap; ring
  rw [h, ← Complex.norm_conj (dir _ (-_))]
  simp only [dir, map_sum, ← phase_neg, mul_neg, neg_neg]

def weight (N k : ℕ) : ℝ := if 4*N ≤ k then win N k else 0

def trunc (N : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ range (8*N), weight N k * ‖dir (8*N) (gap N k x)‖ ^ 2) / ↑(8*N:ℕ)^2

theorem weight_mem (N k : ℕ) : weight N k ∈ Set.Icc (0:ℝ) 1 := by
  unfold weight
  split
  · exact win_mem _ _
  · simp

theorem trunc_mem {N : ℕ} (hN : 0 < N) (x : ℝ) : trunc N x ∈ Set.Icc (0:ℝ) 1 := by
  unfold trunc
  refine ⟨div_nonneg (sum_nonneg fun k _ => mul_nonneg (weight_mem N k).1 (sq_nonneg _))
    (sq_nonneg _), (div_le_one (by positivity)).mpr ?_⟩
  rw [← mass hN x]
  exact sum_le_sum fun k _ => mul_le_of_le_one_left (sq_nonneg _) (weight_mem N k).2

theorem trunc_zero {N : ℕ} (hN : 0 < N) : trunc N 0 = 1 := by
  have hm : 4*N < 8*N := by omega
  unfold trunc gap
  rw [sum_eq_single_of_mem (4*N) (mem_range.mpr hm)]
  · rw [weight, ite_eq_left le_rfl, win_one hN (by omega) (by omega)]
    push_cast
    simp [dir, hN.ne']
  · intro j hj hj'
    rw [zero_sub, ← neg_div, neg_sub]
    rw [← show ((4*N:ℕ):ℝ) = 4*(N:ℝ) by simp]
    rw [dir_orth' (by omega) hm (mem_range.mp hj), ite_eq_right (Ne.symm hj')]
    simp


theorem gap_le {N k : ℕ} (hN : 0 < N) (hk : k < 8*N)
    {x : ℝ} (hx : |x| ≤ 1/16) : |gap N k x| ≤ 3/4 := by
  have hp : (0:ℝ) < N := by positivity
  have hb : (k : ℝ) < 8 * N := by exact_mod_cast hk
  unfold gap
  have hh : |(k - 4*(N:ℝ)) / ↑(8*N:ℕ)| ≤ 1/2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (↑(8*N:ℕ):ℝ)), div_le_iff₀ (by positivity), abs_le]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (abs_sub _ _).trans (by linarith)

theorem gap_ge {N k : ℕ} (hN : 0 < N) {x : ℝ} (hx : |x| ≤ 1/16)
    (hw : weight N k ≠ if 0 ≤ x then 1 else 0) : |x| ≤ |gap N k x| := by
  unfold gap
  rw [abs_le] at hx
  rcases le_or_gt (4*N) k with hk | hk
  · have hk' : 4*(N:ℝ) ≤ k := by exact_mod_cast hk
    have hc : 0 ≤ (k - 4*(N:ℝ)) / ↑(8*N:ℕ) := div_nonneg (by linarith) (by positivity)
    rcases le_or_gt 0 x with hp | hp
    · have h : 5*N < k := by
        by_contra! h
        exact hw (by rw [weight, ite_eq_left hk, ite_eq_left hp, win_one hN (by omega) h])
      have hd : 5*(N:ℝ) < k := by exact_mod_cast h
      have hh : 1/8 ≤ (k-4*(N:ℝ)) / ↑(8*N:ℕ) := by
        rw [le_div_iff₀ (by positivity)]
        push_cast
        linarith
      rw [abs_of_nonneg hp, abs_of_nonpos (by linarith : x - _ ≤ 0)]
      linarith
    rw [abs_of_neg hp, abs_of_neg (by linarith : x - _ < 0)]
    linarith
  have hp : 0 ≤ x := by
    by_contra hp
    exact hw (by rw [weight, ite_eq_right hk.not_ge, ite_eq_right hp])
  have hk' : (k:ℝ) < 4*N := by exact_mod_cast hk
  have hc : (k - 4*(N:ℝ)) / ↑(8*N:ℕ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by linarith) (by positivity)
  rw [abs_of_nonneg hp, abs_of_nonneg (by linarith : 0 ≤ x - _)]
  linarith


theorem trunc_error {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : |x| ≤ 1/16) (hne : x ≠ 0) :
    |trunc N x - (if 0 ≤ x then 1 else 0)| ≤ (2 / |x|)^2 / ↑(8*N:ℕ) := by
  let m := 8*N
  let c : ℝ := if 0 ≤ x then 1 else 0
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have hc : c ∈ Set.Icc (0:ℝ) 1 := by unfold c; split <;> simp
  unfold trunc
  rw [div_sub' (by positivity), mul_comm _ c, abs_div, abs_of_pos (by positivity : 0 < (m:ℝ)^2)]
  rw [div_le_div_iff₀ (by positivity) hm]
  rw [show (2 / |x|) ^ 2 * (m:ℝ)^2 = ((2 / |x|)^2*m)*m by ring]
  refine mul_le_mul_of_nonneg_right ?_ hm.le
  rw [← mass hN x, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ range m, (2 / |x|)^2 := by
      refine sum_le_sum fun k hk => ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖dir (8*N) (gap N k x)‖)]
      by_cases hw : weight N k = c
      · rw [hw, sub_self, abs_zero, zero_mul]
        exact sq_nonneg _
      have ht : |weight N k - c| ≤ 1 := by
        have h := weight_mem N k
        rw [abs_le]
        constructor <;> linarith [h.1, h.2, hc.1, hc.2]
      exact (mul_le_of_le_one_left (sq_nonneg _) ht).trans (pow_le_pow_left₀ (norm_nonneg _)
        (dir_le (gap_le hN (mem_range.mp hk) hx) (abs_pos.mpr hne) (gap_ge hN hx hw) _) _)
    _ = _ := by simp [mul_comm, m]


def gridSize (n : ℕ) := (n+1)^3

theorem gridSize_pos (n : ℕ) : 0 < gridSize n := by unfold gridSize; positivity

theorem trunc_limit (b : ℝ) :
    Tendsto (fun n : ℕ => trunc (gridSize n) (b / ↑(n+1:ℕ))) atTop
      (𝓝 (if 0 ≤ b then 1 else 0)) := by
  by_cases hb : b = 0
  · simp [hb, trunc_zero (gridSize_pos _)]
  have hlim : Tendsto (fun n : ℕ => (↑(n+1:ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have he := tendsto_const_nhds.div_atTop (a := b) hlim
  have he' := tendsto_const_nhds.div_atTop (a := (2 / |b|)^2 / 8) hlim
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he'
  filter_upwards [he.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/16))] with n hn
  have hn' : 0 < (↑(n+1:ℕ) : ℝ) := by positivity
  rw [Real.dist_eq]
  have h := trunc_error (gridSize_pos n) hn.le (div_ne_zero hb hn'.ne')
  simp only [le_div_iff₀ hn', zero_mul] at h
  refine h.trans (le_of_eq ?_)
  rw [abs_div, abs_of_pos hn']
  unfold gridSize
  push_cast
  field_simp

end RieszBases.Cutoff
