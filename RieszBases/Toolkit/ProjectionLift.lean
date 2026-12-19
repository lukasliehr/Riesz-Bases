module

public import RieszBases.Toolkit.Exchange

@[expose] public section

/-!
# Projection bounds for the suspension

The spectral model selects at most one mode over each lattice spectral point.
Only the overlap of that mode with the phase vector is needed to transfer
the projection bound.
-/

open scoped InnerProductSpace

namespace RieszBases.Kato

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {P Q : H →L[ℂ] H} {c : ℝ}

private theorem complement_le (hQ : IsStarProjection Q) (hc : 0 ≤ c)
    {x : H} (h : c * ‖x‖ ≤ ‖Q x‖) :
    ‖x - Q x‖ ≤ Real.sqrt (1 - c ^ 2) * ‖x‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [mul_pow]
  have hs : 1 - c ^ 2 ≤ Real.sqrt (1 - c ^ 2) ^ 2 := by
    rcases le_total 0 (1 - c ^ 2) with hp | hn
    · exact (Real.sq_sqrt hp).ge
    · exact hn.trans (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖x‖)
  nlinarith only [sp_pyth hQ x, pow_le_pow_left₀ (by positivity) h 2, h1]

private theorem on_kernel_le (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hc : 0 ≤ c) (h : ∀ x, Q x = x → c * ‖x‖ ≤ ‖P x‖)
    {x : H} (hx : P x = 0) : ‖Q x‖ ≤ Real.sqrt (1 - c ^ 2) * ‖x‖ := by
  by_cases hz : Q x = 0
  · rw [hz, norm_zero]; positivity
  have he : ⟪Q x - P (Q x), x⟫_ℂ = ⟪Q x, Q x⟫_ℂ := by
    rw [inner_sub_left, inner_apply_left hP, hx, inner_zero_right, sub_zero,
      inner_apply_left hQ, inner_apply_left hQ, apply_apply hQ]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    ‖Q x‖ * ‖Q x‖ = ‖⟪Q x - P (Q x), x⟫_ℂ‖ := by
      rw [he, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), sq]
    _ ≤ ‖Q x - P (Q x)‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ Real.sqrt (1 - c ^ 2) * ‖Q x‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_right (complement_le hP hc (h _ (apply_apply hQ x))) (norm_nonneg _)
    _ = _ := by ring

/-- Two uniform overlap estimates imply the quantitative projection gap. -/
theorem norm_sub_of_overlap (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hc : 0 ≤ c)
    (h : ∀ x, P x = x → c * ‖x‖ ≤ ‖Q x‖)
    (h' : ∀ x, Q x = x → c * ‖x‖ ≤ ‖P x‖) :
    ‖P - Q‖ ≤ Real.sqrt (1 - c ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  let y := P x - Q (P x)
  let z := -Q (x - P x)
  have he : (P - Q) x = y + z := by
    simp only [sub_apply, y, z, map_sub]; abel
  have ho : ⟪y,z⟫_ℂ = 0 := by
    have hy : Q y = 0 := by unfold y; rw [map_sub, apply_apply hQ, sub_self]
    rw [show z = -Q (x - P x) from rfl, inner_neg_right, ← inner_apply_left hQ, hy,
      inner_zero_left, neg_zero]
  have h1 : ‖y‖ ≤ Real.sqrt (1 - c ^ 2) * ‖P x‖ :=
    complement_le hQ hc (h _ (apply_apply hP x))
  have h2 : ‖z‖ ≤ Real.sqrt (1 - c ^ 2) * ‖x - P x‖ := by
    unfold z
    rw [norm_neg]
    exact on_kernel_le hP hQ hc h' (by rw [map_sub, apply_apply hP, sub_self])
  rw [he]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [mul_pow, sp_pyth hP x, mul_add, ← mul_pow, ← mul_pow, sq (‖y+z‖),
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, ← sq, ← sq]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 _) (pow_le_pow_left₀ (norm_nonneg _) h2 _)

/-- Lift a comparison on the lattice to the suspension. V inserts the phase
vector and A takes the corresponding Fourier coefficient. -/
theorem lift_gap {M : H →L[ℂ] H} {P₁ N : G →L[ℂ] G}
    (hM : IsStarProjection M) (hP₁ : IsStarProjection P₁) (hN : IsStarProjection N)
    (V : H →ₗᵢ[ℂ] G) (A : G →L[ℂ] H) (hNdef : ∀ y, N y = V (M (A y)))
    {γ : ℝ} (hγ : γ < 1) (hgap : ‖P - M‖ ≤ γ) (hc : 0 < c)
    (hsel : ∀ x, c * ‖P x‖ ≤ ‖P₁ (V x)‖)
    (hcoeff : ∀ y, P₁ y = y → P (A y) = A y ∧ c * ‖y‖ ≤ ‖A y‖) :
    ‖P₁ - N‖ ≤ Real.sqrt (1 - (c * (1 - γ))^2) ∧
      Real.sqrt (1 - (c * (1 - γ))^2) < 1 := by
  have hγ' : 0 < 1 - γ := by linarith
  refine ⟨norm_sub_of_overlap hP₁ hN (mul_pos hc hγ').le ?_ ?_, ?_⟩
  · intro y hy
    obtain ⟨he, hb⟩ := hcoeff y hy
    rw [hNdef, V.norm_map, mul_comm c, mul_assoc]
    exact (mul_le_mul (sub_le_sub_left hgap 1) hb (by positivity)
      (hγ'.le.trans (sub_le_sub_left hgap 1))).trans (norm_apply_ge he)
  · intro y hy
    have hey : V (M (A y)) = y := by rw [← hNdef, hy]
    have hn : ‖M (A y)‖ = ‖y‖ := by rw [← V.norm_map, hey]
    have hl := norm_apply_ge (M := P) (apply_apply hM (A y))
    rw [norm_sub_rev M P, hn] at hl
    have h1 := hsel (M (A y))
    rw [hey] at h1
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (sub_le_sub_left hgap 1) (norm_nonneg y)).trans hl) hc.le).trans h1
  · rw [Real.sqrt_lt' one_pos]
    nlinarith [sq_pos_of_pos (mul_pos hc hγ')]

end RieszBases.Kato
