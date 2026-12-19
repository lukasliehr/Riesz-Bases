module

public import RieszBases.Necessity.Cutoff.Grid

@[expose] public section

/-!
# Vector-valued sampling and projection

A discrete version of the circle argument for polynomials of degree < 2N
on the 8N grid. The opposite mixed terms remain orthogonal on this grid.
-/

open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

open CircleCut

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def wave (m : ℕ) (k : ℤ) (i : ℕ) : ℂ := phase (i * ((k:ℝ) / m))

inductive Samples (m : ℕ) (s : ℤ → Prop) : (ℕ → X) → Prop
  | zero : Samples m s (fun _ => 0)
  | add {f g} : Samples m s f → Samples m s g → Samples m s (fun i => f i + g i)
  | mode {n : ℤ} (hn : s n) (x : X) : Samples m s (fun i => wave m n i • x)

variable {m : ℕ} {s r u : ℤ → Prop}

theorem Samples.sum {ι : Type*} (I : Finset ι) (f : ι → ℕ → X)
    (hs : ∀ i ∈ I, Samples m s (f i)) : Samples m s (fun t => ∑ i ∈ I, f i t) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Samples.zero (m := m) (s := s) (X := X))
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact .add (hs a (mem_insert_self _ _)) (ih fun i hi => hs i (mem_insert_of_mem hi))

theorem wave_sub (a b : ℤ) (i : ℕ) : wave m (a-b) i = wave m a i * conj (wave m b i) := by
  unfold wave
  rw [← phase_sub, Int.cast_sub, sub_div, mul_sub]


theorem Samples.orthogonal {f g : ℕ → K} (hm : 0 < m)
    (hf : Samples m s f) (hg : Samples m r g)
    (hd : ∀ i j, s i → r j → j - i ≠ 0 ∧ |j - i| < m) :
    ∑ t ∈ range m, ⟪f t, g t⟫_ℂ = 0 := by
  induction hf with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [inner_add_left, sum_add_distrib, h₁, h₂, add_zero]
  | @mode i hi x =>
    induction hg with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [inner_add_right, sum_add_distrib, h₁, h₂, add_zero]
    | @mode j hj y =>
      obtain ⟨hne, hlt⟩ := hd _ _ hi hj
      simp only [inner_smul_left, inner_smul_right, ← mul_assoc,
        ← wave_sub, ← sum_mul]
      change dir _ _ * _ = 0
      rw [dir_orth hm hlt, ite_eq_right hne, zero_mul]

variable (p : Pairing X K)

theorem Samples.pair {f g : ℕ → X}
    (hf : Samples m s f) (hg : Samples m r g) (hu : ∀ i j, s i → r j → u (i - j)) :
    Samples m u (fun t => p.op (f t) (g t)) := by
  induction hf with
  | zero =>
    have hz : ∀ x, p.op 0 x = 0 := fun x => by simpa using p.scalar 0 1 (0 : X) x
    simp_rw [hz]
    exact .zero
  | add _ _ h₁ h₂ =>
    simp_rw [p.addL]
    exact .add h₁ h₂
  | @mode i hi x =>
    induction hg with
    | zero =>
      have hz : ∀ x, p.op x 0 = 0 := fun x => by simpa using p.scalar 1 0 x (0 : X)
      simp_rw [hz]
      exact .zero
    | add _ _ h₁ h₂ =>
      simp_rw [p.addR]
      exact .add h₁ h₂
    | @mode j hj y =>
      simp_rw [p.scalar, ← wave_sub]
      exact .mode (hu i j hi hj) (p.op x y)


def gauge (x : X) : ℝ := Real.sqrt ‖p.op x x‖

theorem gauge_nonneg (x : X) : 0 ≤ gauge p x := Real.sqrt_nonneg _

theorem gauge_sq (x : X) : gauge p x ^ 2 = ‖p.op x x‖ := Real.sq_sqrt (norm_nonneg _)

theorem gauge_smul (c : ℂ) (x : X) : gauge p (c • x) = ‖c‖ * gauge p x := by
  simp only [gauge, p.scalar, norm_smul, norm_mul, Complex.norm_conj, Real.sqrt_mul
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Real.sqrt_mul_self (norm_nonneg _)]

theorem gauge_zero : gauge p 0 = 0 := by simpa using gauge_smul p 0 (0:X)

theorem mixed (x y : X) : ‖p.op x y‖ ≤ gauge p x * gauge p y := by
  apply le_of_sq_le_sq _ (mul_nonneg (gauge_nonneg _ _) (gauge_nonneg _ _))
  rw [mul_pow, gauge_sq, gauge_sq]
  exact p.estimate x y

theorem gauge_add (x y : X) : gauge p (x+y) ≤ gauge p x + gauge p y := by
  apply le_of_sq_le_sq _ (add_nonneg (gauge_nonneg _ _) (gauge_nonneg _ _))
  rw [gauge_sq, p.addL, p.addR, p.addR]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  nlinarith only [mixed p x y, mixed p y x, gauge_sq p x, gauge_sq p y]

theorem gauge_sum {ι : Type*} (I : Finset ι) (x : ι → X) :
    gauge p (∑ i ∈ I, x i) ≤ ∑ i ∈ I, gauge p (x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [gauge_zero]
  | @insert _ _ hi ih => rw [sum_insert hi, sum_insert hi]; exact (gauge_add _ _ _).trans (add_le_add_right ih _)

variable {N : ℕ}

theorem sample_bound (hN : 0 < N) {z w : ℕ → X}
    (hz : Samples (8*N) (fun i => 0 ≤ i ∧ i < 2*(N:ℤ)) z)
    (hw : Samples (8*N) (fun i => -(2*(N:ℤ)) < i ∧ i < 0) w) :
    ∑ i ∈ range (8*N), (gauge p (z i))^4 ≤
      4 * ∑ i ∈ range (8*N), (gauge p (z i + w i))^4 := by
  have hp := Samples.pair p (u := fun i => 0 < i ∧ i < 4*(N:ℤ)) hz hw
    (by intro i j hi hj; omega)
  have hn := Samples.pair p (u := fun i => -(4*(N:ℤ)) < i ∧ i < 0) hw hz
    (by intro i j hi hj; omega)
  have ho := Samples.orthogonal (by omega) hp hn (by intro i j hi hj; rw [abs_lt]; omega)
  have hs := sum_le_sum (s := range (8*N)) fun i _ => p.pointwise (z i) (w i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← map_sum, ho, map_zero, mul_zero, add_zero] at hs
  simpa only [show 4 = 2 * 2 from rfl, pow_mul, gauge_sq] using hs


def freq (N k : ℕ) : ℤ := k - 4 * (N:ℤ)

def coeff (N k : ℕ) (x : ℕ → X) : X :=
  (win N k / (↑(8*N:ℕ) : ℂ)) •
    ∑ i ∈ range (8*N), conj (wave (8*N) (freq N k) i) • x i

def plus (N : ℕ) (x : ℕ → X) (i : ℕ) : X :=
  ∑ k ∈ range (8*N), if 4*N ≤ k then wave (8*N) (freq N k) i • coeff N k x else 0

def minus (N : ℕ) (x : ℕ → X) (i : ℕ) : X :=
  ∑ k ∈ range (8*N), if 4*N ≤ k then 0 else wave (8*N) (freq N k) i • coeff N k x

theorem plus_samples (N : ℕ) (x : ℕ → X) :
    Samples (8*N) (fun i => 0 ≤ i ∧ i < 2*(N:ℤ)) (plus N x) := by
  refine Samples.sum _ (fun k i => if 4*N ≤ k then wave (8*N) (freq N k) i • coeff N k x
    else 0) ?_
  intro k _
  by_cases hk : 4*N ≤ k
  · by_cases hk' : 6*N ≤ k
    · simp [coeff, win_zero (Or.inr hk'), Samples.zero]
    simp only [ite_eq_left hk]
    exact .mode (by unfold freq; omega) _
  simp [hk, Samples.zero]

theorem minus_samples (N : ℕ) (x : ℕ → X) :
    Samples (8*N) (fun i => -(2*(N:ℤ)) < i ∧ i < 0) (minus N x) := by
  refine Samples.sum _ (fun k i => if 4*N ≤ k then 0 else wave (8*N) (freq N k) i • coeff N k x) ?_
  intro k _
  by_cases hk : 4*N ≤ k
  · simp [hk, Samples.zero]
  by_cases hk' : k ≤ 2*N
  · simp [coeff, win_zero (Or.inl hk'), Samples.zero]
  simp only [ite_eq_right hk]
  exact .mode (by unfold freq; omega) _


theorem full_samples (N : ℕ) (x : ℕ → X) (i : ℕ) :
    plus N x i + minus N x i =
    ((↑(8*N:ℕ) : ℂ)⁻¹) • ∑ j ∈ range (8*N),
      kernel N (i/↑(8*N:ℕ) - j/↑(8*N:ℕ)) • x j := by
  unfold plus minus
  rw [← sum_add_distrib]
  have h (k : ℕ) : (if 4*N ≤ k then wave (8*N) (freq N k) i • coeff N k x else 0) +
      (if 4*N ≤ k then 0 else wave (8*N) (freq N k) i • coeff N k x) =
      wave (8*N) (freq N k) i • coeff N k x := by split <;> simp
  simp only [h]
  simp only [coeff, smul_sum, kernel, sum_smul, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have hw : wave (8*N) (freq N k) i * conj (wave (8*N) (freq N k) j) =
      phase ((k - 4*(N:ℝ))*(i/↑(8*N:ℕ) - j/↑(8*N:ℕ))) := by
    unfold wave freq
    rw [← phase_sub]
    push_cast
    congr 1
    ring
  rw [← hw]
  congr 1
  ring

theorem gauge_full (hN : 0 < N) (x : ℕ → X) {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ i, gauge p (x i) ≤ a) (i : ℕ) :
    gauge p (plus N x i + minus N x i) ≤ 2 * a := by
  let m := 8*N
  have hm : (0:ℝ) < m := by unfold m; positivity
  rw [full_samples, gauge_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hm]
  refine (gauge_sum p _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range m, ‖kernel N (i/(m:ℝ) - j/m)‖ * a := by
      refine sum_le_sum fun j _ => ?_
      rw [gauge_smul]
      exact mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)
    _ ≤ (2 * m : ℝ) * a := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (kernel_sum hN _) ha
    _ = _ := by unfold m; ring

theorem sum_sq_avg {m : ℕ} (f : ℕ → ℝ) :
    (∑ i ∈ range m, f i)^2 ≤ m * ∑ i ∈ range m, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ)) f

theorem gauge_plus (hN : 0 < N) (x : ℕ → X) {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ i, gauge p (x i) ≤ a) :
    ∑ i ∈ range (8*N), gauge p (plus N x i) ≤ ↑(8*N:ℕ) * (4 * a) := by
  let m := 8*N
  let f (i : ℕ) := gauge p (plus N x i)
  have he : ∑ i ∈ range m, (gauge p (plus N x i + minus N x i))^4 ≤ (m : ℝ) * (2*a)^4 := by
    rw [← show ∑ _i ∈ range m, (2*a)^4 = (m:ℝ) * (2*a)^4 by simp]
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (gauge_nonneg _ _) (gauge_full p hN x ha hx i) _
  have hb : ∑ i ∈ range m, f i ^ 4 ≤ (m : ℝ) * (4*a)^4 := by
    refine (sample_bound p hN (plus_samples N x) (minus_samples N x)).trans ?_
    refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    nlinarith [show 0 ≤ (m:ℝ) * a ^ 4 by positivity]
  have hc : ∑ i ∈ range m, f i ^ 2 ≤ (m : ℝ) * (4*a)^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← pow_mul, sq (m:ℝ), mul_assoc]
    exact (sum_sq_avg _).trans <| mul_le_mul_of_nonneg_left
      (by simpa only [← pow_mul] using hb) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq (↑(8*N:ℕ) : ℝ), mul_assoc]
  exact (sum_sq_avg _).trans <| mul_le_mul_of_nonneg_left hc (by positivity)


/-- Demodulate and average the projected samples. -/
def recover (N : ℕ) (T : ℕ → X →ₗ[ℂ] X) (x : ℕ → X) : X :=
  (↑(8*N:ℕ) : ℂ)⁻¹ • ∑ i ∈ range (8*N), T i (plus N x i)

theorem gauge_recover (hN : 0 < N) (T : ℕ → X →ₗ[ℂ] X) (x : ℕ → X)
    (ht : ∀ i y, gauge p (T i y) ≤ gauge p y) {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ i, gauge p (x i) ≤ a) :
    gauge p (recover N T x) ≤ 4 * a := by
  rw [recover, gauge_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  exact (gauge_sum p _ _).trans ((sum_le_sum fun i _ => ht i _).trans (gauge_plus p hN x ha hx))

end RieszBases.Cutoff
