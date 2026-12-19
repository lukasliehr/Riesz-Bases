module

public import RieszBases.Toolkit.CircleCut

@[expose] public section

/-!
# A finite sampling grid for the circle estimate

We work with 8N samples, and frequencies indexed by k = 0,...,8N-1
representing k-4N. A rectangular averaging window gives a multiplier
identically one on the middle 2N frequencies, with uniformly bounded
kernel in the normalized counting norm.
-/

open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

def phase (x : ℝ) : ℂ := Complex.exp ((x * (2 * Real.pi) : ℝ) * Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, add_mul, Complex.ofReal_add, Complex.exp_add]

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp [phase, ← Complex.exp_conj, map_ofNat]

theorem phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

theorem phase_nat_mul (m : ℕ) (x : ℝ) : phase (m*x) = phase x ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

def dir (m : ℕ) (x : ℝ) : ℂ := ∑ j ∈ range m, phase (j*x)


theorem phase_int (k : ℤ) : phase k = 1 := by
  simpa [phase, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I k

theorem phase_ne_one {x : ℝ} (hx : x ≠ 0) (h : |x| < 1) : phase x ≠ 1 := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have heq : x = (n : ℝ) := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ (show (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
    simpa [mul_assoc] using hn
  rw [heq] at h hx
  have hint : |n| < 1 := by exact_mod_cast h
  rw [abs_lt] at hint
  have : n = 0 := by omega
  simp [this] at hx

theorem dir_geom (m : ℕ) (x : ℝ) :
    dir m x * (phase x - 1) = phase (m*x) - 1 := by
  simp only [dir, phase_nat_mul, geom_sum_mul]

theorem dir_orth {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : |k| < m) :
    dir m (k / (m : ℝ)) = if k = 0 then (m : ℂ) else 0 := by
  split_ifs with h
  · simp [h, dir]
  have hpos : (0 : ℝ) < m := by exact_mod_cast hm
  have e : phase (k / (m : ℝ)) ≠ 1 := by
    apply phase_ne_one (div_ne_zero (by exact_mod_cast h) hpos.ne')
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
    exact_mod_cast hk
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr e)
  rw [dir_geom, mul_div_cancel₀ _ hpos.ne', phase_int, sub_self]

theorem dir_orth' {m : ℕ} (hm : 0 < m) {a b : ℕ} (ha : a < m) (hb : b < m) :
    dir m ((a - (b : ℝ)) / m) = if a = b then (m : ℂ) else 0 := by
  have hd : |(a : ℤ) - b| < m := by rw [abs_lt]; omega
  simpa [sub_eq_zero] using dir_orth hm hd

theorem dir_sq (m : ℕ) (x : ℝ) :
    ((‖dir m x‖ ^ 2 : ℝ) : ℂ) =
    ∑ i ∈ range m, ∑ j ∈ range m, phase ((i-(j : ℝ))*x) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, dir, map_sum, sum_mul]
  simp_rw [mul_sum, sub_mul, phase_sub]

theorem dir_parseval {m n : ℕ} (hm : 0 < m) (hn : n ≤ m) (x : ℝ) :
    ∑ i ∈ range m, ‖dir n (x + (i:ℝ) / m)‖ ^ 2 = (n:ℝ) * m := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, dir_sq, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ range n, (m:ℂ) := by
      refine sum_congr rfl fun j hj => ?_
      rw [sum_comm]
      rw [← show phase (((j:ℝ) - j) * x) * m = (m:ℂ) by simp]
      rw [← sum_ite_eq (range n) j (fun k => phase ((j-(k:ℝ))*x) * m)
        |>.trans (ite_eq_left hj)]
      refine sum_congr rfl fun k hk => ?_
      have e := dir_orth' hm ((mem_range.mp hj).trans_le hn) ((mem_range.mp hk).trans_le hn)
      rw [← show phase (((j:ℝ)-k)*x) * dir m ((j-(k:ℝ))/m) =
          (if j = k then phase ((j-(k:ℝ))*x) * (m:ℂ) else 0) by
        rw [e, mul_ite, mul_zero], dir, mul_sum]
      exact sum_congr rfl fun l _ => by rw [← phase_add]; congr 1; ring
    _ = _ := by simp

/-- A frequency window equal to one on the middle part of the grid. -/
def win (N k : ℕ) : ℝ :=
  (∑ j ∈ range N, if 3*N ≤ k+j ∧ k+j < 6*N then (1:ℝ) else 0) / N

theorem win_mem (N k : ℕ) : win N k ∈ Set.Icc (0:ℝ) 1 := by
  unfold win
  constructor
  · positivity
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp
  rw [div_le_one (by positivity)]
  simpa using sum_le_sum (s := range N) (f := fun j =>
    if 3*N ≤ k+j ∧ k+j < 6*N then (1:ℝ) else 0)
    (g := fun _ => (1:ℝ)) (by intro j _; split <;> simp)

theorem win_one {N k : ℕ} (hN : 0 < N) (hk : 3*N ≤ k) (hk' : k ≤ 5*N) :
    win N k = 1 := by
  unfold win
  rw [sum_ite_of_true fun i hi => by rw [mem_range] at hi; omega]
  simp [hN.ne']

theorem win_zero {N k : ℕ} (hk : k ≤ 2*N ∨ 6*N ≤ k) : win N k = 0 := by
  unfold win
  rw [sum_ite_of_false fun i hi => by rw [mem_range] at hi; omega]
  simp


def kernel (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ range (8*N), (win N k : ℂ) * phase ((k - 4*(N:ℝ)) * x)

theorem kernel_eq (N : ℕ) (x : ℝ) :
    kernel N x = (dir N (-x) * (phase (-(N*x)) * dir (3*N) x)) / N := by
  simp only [kernel, win, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum,
    div_mul_eq_mul_div, ← Finset.sum_div, sum_mul]
  congr 1
  rw [sum_comm]
  unfold dir
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, one_mul, zero_mul, ← sum_filter, mul_sum]
  refine sum_bij' (fun k _ => k+j-3*N) (fun l _ => l+3*N-j) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_filter, mem_range]; intros; omega
  · simp only [mem_filter, mem_range]; intros; omega
  · simp only [mem_filter, mem_range]; intros; omega
  · intros; omega
  intro k hk
  simp only [mem_filter, mem_range] at hk
  rw [← phase_add, ← phase_add, Nat.cast_sub hk.2.1]
  push_cast
  congr 1
  ring

theorem kernel_sum {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ∑ i ∈ range (8*N), ‖kernel N (x - (i:ℝ) / ↑(8*N : ℕ))‖ ≤ 2 * ↑(8*N : ℕ) := by
  have hm : 0 < 8*N := by omega
  have hpos : (0:ℝ) < N := by positivity
  have e : ∀ i : ℕ, ‖dir (3*N) (x-i/↑(8*N : ℕ))‖ =
      ‖dir (3*N) (-x+i/↑(8*N : ℕ))‖ := by
    intro i
    nth_rw 1 [← Complex.norm_conj]
    simp only [dir, map_sum, ← phase_neg, ← mul_neg, neg_sub]
    rw [sub_eq_neg_add]
  simp only [kernel_eq, norm_div, norm_mul, phase_norm, one_mul, Complex.norm_natCast,
    e, neg_sub, ← Finset.sum_div]
  rw [div_le_iff₀ hpos]
  have h := dir_parseval hm (show N ≤ 8*N by omega) (-x)
  have h' := dir_parseval hm (show 3*N ≤ 8*N by omega) (-x)
  have hcs := sum_mul_sq_le_sq_mul_sq (range (8*N))
    (fun i => ‖dir N (-x+i/↑(8*N : ℕ))‖) (fun i => ‖dir (3*N) (-x+i/↑(8*N : ℕ))‖)
  rw [h, h'] at hcs
  apply le_of_sq_le_sq _ (by positivity)
  simpa only [e, sub_eq_neg_add, add_comm] using hcs.trans
    (show (N:ℝ) * ↑(8*N : ℕ) * (↑(3*N : ℕ)*(↑(8*N : ℕ):ℝ)) ≤ (2 * ↑(8*N : ℕ) * (N:ℝ))^2 by
      push_cast; nlinarith [show 0 ≤ (N:ℝ)^4 by positivity])
