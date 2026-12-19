module

public import Mathlib

@[expose] public section

/-!
# Multiscale inversion, Proposition 4.2, Step 5

Use δ = t^(2·3^J). All weights are now integral. After conjugating the
analysis operator with the two coordinate isomorphisms, the j-th coefficient
Bⱼ has identity diagonal on block j. Every other nonzero block has its row
or column strictly before j. An operator-norm Taylor expansion suffices.
-/

open Filter Topology

namespace RieszBases.Multiscale

variable {J : ℕ}

/-- Half the order of the j-th term under the change of parameter. -/
def weight (j : Fin (J+1)) : ℕ := 3 ^ J - 3 ^ (J - j.val)

theorem weight_lt (j : Fin (J+1)) : weight j < 3 ^ J := by
  unfold weight
  have : 0 < 3 ^ (J - j.val) := by positivity
  have : 0 < 3 ^ J := by positivity
  omega

theorem weight_gap {i j : Fin (J+1)} (hi : i < j) (k : Fin (J+1)) :
    weight i + weight k < 2 * weight j := by
  have hij : J - j.val + 1 ≤ J - i.val := by omega
  have hi' := Nat.pow_le_pow_right (by decide : 0 < 3) hij
  rw [pow_succ] at hi'
  have hj : 3 ^ (J - j.val) ≤ 3 ^ J := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hi'' : 3 ^ (J - i.val) ≤ 3 ^ J := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hk := weight_lt k
  unfold weight at *
  omega

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
local notation "Op" => (G →L[ℂ] G)

/-- The algebraic condition on the Taylor coefficients. The index zero
represents the complement of the kernel of the unperturbed operator. -/
structure Triangular (P B : Fin (J+1) → Op) : Prop where
  total : ∑ i, P i = 1
  diagonal : ∀ i, P i * B i * P i = P i
  vanishes : ∀ k j i, j ≤ k → j ≤ i → (k ≠ j ∨ i ≠ j) → P k * B j * P i = 0

variable {P B : Fin (J+1) → (G →L[ℂ] G)}

omit [CompleteSpace G] in
theorem Triangular.order (h : Triangular P B) (k j i : Fin (J+1))
    (hne : P k * B j * P i ≠ 0) :
    (k = j ∧ i = j) ∨ weight k + weight i < 2 * weight j := by
  by_cases hk : k < j
  · exact Or.inr (weight_gap hk i)
  by_cases hi : i < j
  · exact Or.inr (by rw [add_comm]; exact weight_gap hi k)
  exact Or.inl (by by_contra! h'; exact hne (h.vanishes k j i (le_of_not_gt hk)
    (le_of_not_gt hi) (or_iff_not_imp_left.mpr fun hkj => h' (not_ne_iff.mp hkj))))

omit [CompleteSpace G] in
private theorem normalized_zero (h : Triangular P B) (k j i : Fin (J+1)) :
    (0 : ℝ) ^ (2 * weight j - (weight k + weight i)) • (P k * B j * P i) =
      if k = j then (if i = j then P j else 0) else 0 := by
  by_cases he : k = j ∧ i = j
  · obtain ⟨rfl, rfl⟩ := he
    simp [two_mul, h.diagonal]
  have hz : (if k = j then (if i = j then P j else 0) else 0) = 0 := by
    split_ifs <;> simp_all
  rw [hz]
  by_cases h0 : P k * B j * P i = 0
  · rw [h0, smul_zero]
  have ho := (h.order k j i h0).resolve_left he
  rw [zero_pow (by omega : 2 * weight j - (weight k + weight i) ≠ 0), zero_smul]

omit [CompleteSpace G] in
private theorem cancel_power {t : ℝ} (ht : t ≠ 0) (a b : ℕ) (X : Op)
    (hx : X ≠ 0 → a ≤ b) :
    (t⁻¹ ^ a) • (t ^ b • X) = t ^ (b - a) • X := by
  by_cases hz : X = 0
  · rw [hz, smul_zero, smul_zero, smul_zero]
  rw [smul_smul, inv_pow, inv_mul_eq_div, pow_sub₀ _ ht (hx hz), div_eq_mul_inv]

omit [CompleteSpace G] in
private theorem undo_sandwich {A D : Op} (h : Function.Bijective ⇑(D * A * D)) :
    Function.Bijective ⇑A := by
  have hi : Function.Injective D :=
    Function.Injective.of_comp (f := D ∘ A) (g := D) h.1
  have hs : Function.Surjective D :=
    Function.Surjective.of_comp (f := D) (g := A ∘ D) h.2
  exact (Function.Bijective.of_comp_iff A ⟨hi, hs⟩).mp
    (Function.Bijective.of_comp_left (f := D) (g := A ∘ D) h hi)

/-- Step 5 of Proposition 4.2. The remainder is t^m times an operator
continuous at zero. In the application m = 4·weight 1 for J > 0. -/
theorem Triangular.eventually_bijective (h : Triangular P B) {m : ℕ}
    (hm : 2 * 3^J ≤ m) {U A : ℝ → Op} (hu : ContinuousAt U 0)
    (ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), A t =
      (∑ j, t ^ (2 * weight j) • B j) + t ^ m • U t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Bijective ⇑(A t) := by
  let D := fun t : ℝ => ∑ i, (t⁻¹ ^ weight i) • P i
  let F := fun t : ℝ => ∑ k, ∑ i,
    ((∑ j, t ^ (2 * weight j - (weight k + weight i)) • (P k * B j * P i)) +
      t ^ (m - (weight k + weight i)) • (P k * U t * P i))
  have hlt : ∀ k i : Fin (J+1), weight k + weight i < m :=
    fun k i => by have := weight_lt k; have := weight_lt i; omega
  have hF : ContinuousAt F 0 := by
    unfold F
    fun_prop
  have hF0 : F 0 = 1 := by
    unfold F
    have hz : ∀ k i : Fin (J+1), (0 : ℝ) ^ (m - (weight k + weight i)) = 0 :=
      fun k i => zero_pow (Nat.sub_pos_of_lt (hlt k i)).ne'
    simp_rw [normalized_zero h, hz, zero_smul, add_zero]
    simpa using h.total
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (F t) := by
    change F ⁻¹' {X | IsUnit X} ∈ 𝓝[>] (0 : ℝ)
    apply hF.continuousWithinAt.preimage_mem_nhdsWithin
    exact Units.isOpen.mem_nhds (show IsUnit (F 0) by rw [hF0]; exact isUnit_one)
  filter_upwards [he, ha, self_mem_nhdsWithin] with t ht htA htpos
  have ht0 : t ≠ 0 := ne_of_gt htpos
  have heq : D t * A t * D t = F t := by
    unfold D F
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
      htA, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, smul_mul_assoc]
      apply cancel_power ht0
      intro hx
      rcases h.order k j i hx with ⟨rfl, rfl⟩ | he'
      · rw [two_mul]
      · exact he'.le
    · rw [mul_smul_comm, smul_mul_assoc]
      exact cancel_power ht0 _ _ _ (fun _ => (hlt k i).le)
  rw [← heq] at ht
  exact undo_sandwich (ContinuousLinearMap.isUnit_iff_bijective.mp ht)

end RieszBases.Multiscale
