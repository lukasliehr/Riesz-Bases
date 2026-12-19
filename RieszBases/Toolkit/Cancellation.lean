module

public import Mathlib

@[expose] public section

/-!
# Cancellation by iterating the defects

A replacement for the comparison argument in Lemma 11.2. Extend the partial
isometry on Q by the identity off Q. For a contraction T, let L and R be
finite lists of operators factoring the defects 1 - T* T and 1 - T T*.
Only a trace identity on the corners Lᵢ* Tⁿ Rⱼ is needed.
-/

open Filter Topology
open scoped InnerProductSpace

namespace RieszBases.Cancellation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

private def partialOrbit (T : Op) (x : H) : ℕ → H
  | 0 => 0
  | k+1 => x + T (partialOrbit T x k)

omit [CompleteSpace H] in
private theorem pow_norm_le {T : Op} (hc : ∀ y, ‖T y‖ ≤ ‖y‖) (x : H) (n : ℕ) :
    ‖(T ^ n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (hc _).trans ih

omit [CompleteSpace H] in
private theorem partial_bound {T : Op} (hc : ∀ y, ‖T y‖ ≤ ‖y‖) {x : H}
    (ho : ∀ y, ⟪x, T y⟫_ℂ = 0) (k : ℕ) :
    ‖partialOrbit T x k‖ ^ 2 ≤ k * ‖x‖ ^ 2 := by
  induction k with
  | zero => simp [partialOrbit]
  | succ k ih =>
    rw [partialOrbit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (ho _)]
    push_cast
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hc (partialOrbit T x k)) 2]

omit [CompleteSpace H] in
private theorem orbit_difference {T : Op} {x : H}
    (hreg : Tendsto (fun n : ℕ => T ((T ^ n) x) - (T ^ n) x) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n : ℕ => (T ^ n) (partialOrbit T x k) - (k : ℂ) • (T ^ n) x)
      atTop (𝓝 0) := by
  induction k with
  | zero => simp [partialOrbit]
  | succ k ih =>
    have h := (T.continuous.continuousAt.tendsto.comp ih).add (hreg.const_smul (k : ℂ))
    simp only [map_zero, smul_zero, zero_add, Function.comp_def] at h
    refine h.congr fun n => ?_
    rw [partialOrbit, map_add, map_sub, map_smul, smul_sub, Nat.cast_succ, add_smul, one_smul,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp (T ^ n) T,
      ← pow_succ, ← pow_succ']
    abel

/-- An asymptotically regular orbit starting orthogonally to the range dies out.
The first k iterates have sum of norm at most √k ‖x‖. A late block of length k
has the same bound, but its sum approaches k times its first term. -/
theorem orbit_tendsto_zero {T : Op} (hc : ∀ y, ‖T y‖ ≤ ‖y‖) {x : H}
    (ho : star T x = 0)
    (hreg : Tendsto (fun n : ℕ => T ((T ^ n) x) - (T ^ n) x) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (T ^ n) x) atTop (𝓝 0) := by
  have hx : ∀ y, ⟪x, T y⟫_ℂ = 0 := by
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint] at ho
    rw [← ContinuousLinearMap.adjoint_inner_left, ho, inner_zero_left]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (‖x‖ ^ 2 / (ε / 2) ^ 2)
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have hk1 := (div_lt_iff₀ (by positivity : 0 < (ε / 2)^2)).mp hk
  have hk2 : ‖partialOrbit T x k‖ < (k : ℝ) * (ε / 2) := by
    nlinarith [partial_bound hc hx k, mul_lt_mul_of_pos_left hk1 hk0,
      show 0 < (k : ℝ) * (ε / 2) by positivity, norm_nonneg (partialOrbit T x k)]
  filter_upwards [Metric.tendsto_nhds.mp (orbit_difference hreg k)
    ((k : ℝ) * (ε / 2)) (by positivity)] with n hn
  rw [dist_zero_right] at hn ⊢
  have h := norm_sub_le ((T ^ n) (partialOrbit T x k))
    ((T ^ n) (partialOrbit T x k) - (k : ℂ) • (T ^ n) x)
  rw [sub_sub_cancel, norm_smul, Complex.norm_natCast] at h
  exact lt_of_mul_lt_mul_left (by linarith [pow_norm_le hc (partialOrbit T x k) n] :
    (k : ℝ) * ‖(T ^ n) x‖ < k * ε) hk0.le

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A finite column factorization of the defect 1 - T* T.
No orthogonality or normalization assumptions on individual columns are needed. -/
def Loss (T : Op) (L : ι → Op) : Prop :=
  ∀ y, ‖y‖ ^ 2 = ‖T y‖ ^ 2 + ∑ i, ‖star (L i) y‖ ^ 2

variable {T : (H →L[ℂ] H)} {L : ι → (H →L[ℂ] H)} {R : κ → (H →L[ℂ] H)}

theorem Loss.contract (hl : Loss T L) (y : H) : ‖T y‖ ≤ ‖y‖ := by
  have h : 0 ≤ ∑ i, ‖star (L i) y‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [hl y, norm_nonneg y]

theorem Loss.telescope (hl : Loss T L) (x : H) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ i, ‖star (L i) ((T ^ n) x)‖ ^ 2 =
      ‖x‖ ^ 2 - ‖(T ^ N) x‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ' T N, mul_apply_eq_comp]
    linarith [hl ((T ^ N) x)]

/-- A sequence whose finite row operators have norm at most one. -/
def RowBound (S : ℕ → Op) : Prop :=
  ∀ x N, ∑ n ∈ Finset.range N, ‖star (S n) x‖ ^ 2 ≤ ‖x‖ ^ 2

theorem Loss.rowBound (hr : Loss (star T) R) (j : κ) :
    RowBound (fun n => T ^ n * R j) := by
  intro y N
  simp only [star_mul, star_pow, mul_apply_eq_comp]
  refine le_trans (Finset.sum_le_sum (g := fun n => ∑ i, ‖star (R i) ((star T ^ n) y)‖ ^ 2)
    fun n _ => Finset.single_le_sum (f := fun i => ‖star (R i) ((star T ^ n) y)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) ?_
  rw [hr.telescope]
  exact sub_le_self _ (sq_nonneg _)

/-- Membership of T - 1 in the ideal, tested on a single vector Ω and
the indicated operators. Take M to be the commutant of the right action. -/
def RowNull (M : Set (Op)) (T : Op) (Ω : H) : Prop :=
  ∀ S : ℕ → Op, (∀ n, S n ∈ M) → RowBound S →
    Tendsto (fun n => T (S n Ω) - S n Ω) atTop (𝓝 0)

private theorem loss_limit (hl : Loss T L) (hr : Loss (star T) R) (Ω : H)
    (ho : ∀ j, star T (R j Ω) = 0) {M : Set (Op)}
    (hm : ∀ n : ℕ, ∀ j, T ^ n * R j ∈ M) (hj : RowNull M T Ω) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, ∑ j, ∑ i,
      ‖star (L i) ((T ^ n) (R j Ω))‖ ^ 2) atTop (𝓝 (∑ j, ‖R j Ω‖ ^ 2)) := by
  have h : ∀ j, Tendsto (fun n : ℕ => (T ^ n) (R j Ω)) atTop (𝓝 0) :=
    fun j => orbit_tendsto_zero hl.contract (ho j)
      (hj _ (fun n => hm n j) (hr.rowBound j))
  simp_rw [Finset.sum_comm (s := Finset.range _) (t := (Finset.univ : Finset κ))]
  refine tendsto_finsetSum _ fun j _ => ?_
  simp_rw [hl.telescope]
  simpa using (tendsto_const_nhds (x := ‖R j Ω‖ ^ 2)).sub ((h j).norm.pow 2)

/-- Cancellation of the two finite defect traces despite a possibly infinite
common subspace. The last assumption follows from the J-trace on the invariant
corner applied to Lᵢ* Tⁿ Rⱼ and its adjoint. -/
theorem defect_balance (hl : Loss T L) (hr : Loss (star T) R) (Ω : H)
    (ho : ∀ j, star T (R j Ω) = 0) (ho' : ∀ i, T (L i Ω) = 0)
    {M : Set (Op)} (hm : ∀ n : ℕ, ∀ j, T ^ n * R j ∈ M)
    (hm' : ∀ n : ℕ, ∀ i, star T ^ n * L i ∈ M)
    (hj : RowNull M T Ω) (hj' : RowNull M (star T) Ω)
    (htr : ∀ (n : ℕ) i j, ‖star (L i) ((T ^ n) (R j Ω))‖ =
      ‖star (R j) ((star T ^ n) (L i Ω))‖) :
    ∑ j, ‖R j Ω‖ ^ 2 = ∑ i, ‖L i Ω‖ ^ 2 := by
  have h₁ := loss_limit hl hr Ω ho hm hj
  have h₂ := loss_limit hr (show Loss (star (star T)) L by rwa [star_star]) Ω
    (by simpa using ho') hm' hj'
  apply tendsto_nhds_unique h₁
  refine h₂.congr fun N => Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  simp_rw [htr]

end RieszBases.Cancellation
