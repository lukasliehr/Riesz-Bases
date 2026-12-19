module

public import Mathlib

@[expose] public section

/-!
# Two real-variable lemmas for the Brunn–Minkowski inequality

* `scalar_bm`, `scalar_bm_eq`: `((1-θ) a^{1/m} + θ b^{1/m})^m ((1-θ)/a + θ/b) ≥ 1`, with equality
  only if `a = b`;
* `exists_quantile`: the inverse of the distribution function `s ↦ ∫_a^s k` of a continuous positive
  probability density on `(a, b)`, with its derivative `1 / k ∘ φ`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

namespace RieszBases

/-- The two factors of the scalar inequality, bounded by the weighted geometric mean. -/
theorem scalar_bm_aux {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    a ^ (1 - θ) * b ^ θ ≤ ((1 - θ) * a ^ (1 / m : ℝ) + θ * b ^ (1 / m : ℝ)) ^ m ∧
      (a ^ (1 - θ) * b ^ θ)⁻¹ ≤ (1 - θ) / a + θ / b := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - θ) (w₂ := θ)
      (p₁ := a ^ (1 / m : ℝ)) (p₂ := b ^ (1 / m : ℝ)) (by linarith) hθ0.le
      (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _) (by ring)
    have h2 : (a ^ (1 / m : ℝ)) ^ (1 - θ) * (b ^ (1 / m : ℝ)) ^ θ =
        (a ^ (1 - θ) * b ^ θ) ^ (1 / m : ℝ) := by
      rw [← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le,
        Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _),
        ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, mul_comm (1 / (m : ℝ)) (1 - θ),
        mul_comm (1 / (m : ℝ)) θ]
    rw [h2] at h1
    have h3 : a ^ (1 - θ) * b ^ θ = ((a ^ (1 - θ) * b ^ θ) ^ (1 / m : ℝ)) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
        inv_mul_cancel₀ hmpos.ne', Real.rpow_one]
    rw [h3]
    exact pow_le_pow_left₀ (by positivity) h1 m
  · have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - θ) (w₂ := θ)
      (p₁ := a⁻¹) (p₂ := b⁻¹) (by linarith) hθ0.le (inv_nonneg.2 ha.le) (inv_nonneg.2 hb.le)
      (by ring)
    rw [Real.inv_rpow ha.le, Real.inv_rpow hb.le, ← mul_inv] at h1
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact h1

/-- **The scalar inequality.** -/
theorem scalar_bm {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ ((1 - θ) * a ^ (1 / m : ℝ) + θ * b ^ (1 / m : ℝ)) ^ m * ((1 - θ) / a + θ / b) := by
  obtain ⟨h1, h2⟩ := scalar_bm_aux ha hb hθ0 hθ1 hm
  have hg : 0 < a ^ (1 - θ) * b ^ θ := by positivity
  calc (1 : ℝ) = a ^ (1 - θ) * b ^ θ * (a ^ (1 - θ) * b ^ θ)⁻¹ := (mul_inv_cancel₀ hg.ne').symm
    _ ≤ _ := mul_le_mul h1 h2 (inv_nonneg.2 hg.le) (hg.le.trans h1)

/-- **Equality in the scalar inequality** forces `a = b`. -/
theorem scalar_bm_eq {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m : ℕ} (hm : 1 ≤ m)
    (heq : ((1 - θ) * a ^ (1 / m : ℝ) + θ * b ^ (1 / m : ℝ)) ^ m * ((1 - θ) / a + θ / b) = 1) :
    a = b := by
  obtain ⟨h1, h2⟩ := scalar_bm_aux ha hb hθ0 hθ1 hm
  have hg : 0 < a ^ (1 - θ) * b ^ θ := by positivity
  set A := ((1 - θ) * a ^ (1 / m : ℝ) + θ * b ^ (1 / m : ℝ)) ^ m with hA
  set B := (1 - θ) / a + θ / b with hB
  have hB2 : B = (a ^ (1 - θ) * b ^ θ)⁻¹ := by
    refine le_antisymm ?_ h2
    by_contra hlt
    push Not at hlt
    have : 1 < A * B := by
      calc (1 : ℝ) = a ^ (1 - θ) * b ^ θ * (a ^ (1 - θ) * b ^ θ)⁻¹ := (mul_inv_cancel₀ hg.ne').symm
        _ < a ^ (1 - θ) * b ^ θ * B := mul_lt_mul_of_pos_left hlt hg
        _ ≤ A * B := mul_le_mul_of_nonneg_right h1 (by
            rw [hB]; have := hθ0; positivity)
    linarith
  have h3 : a⁻¹ ^ (1 - θ) * b⁻¹ ^ θ = (1 - θ) * a⁻¹ + θ * b⁻¹ := by
    rw [Real.inv_rpow ha.le, Real.inv_rpow hb.le, ← mul_inv, ← hB2, hB, div_eq_mul_inv,
      div_eq_mul_inv]
  have := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos (by linarith) hθ0
    (inv_nonneg.2 ha.le) (inv_nonneg.2 hb.le) (by ring)).1 h3
  exact inv_injective this

/-- **Quantile functions.** For a continuous positive probability density `k` on `(a, b)`, the
inverse `φ` of `s ↦ ∫_a^s k` maps `(0, 1)` onto `(a, b)`, is strictly increasing and has
derivative `1 / k (φ t)`. -/
theorem exists_quantile {a b : ℝ} (hab : a < b) {k : ℝ → ℝ} (hk : ContinuousOn k (Ioo a b))
    (hpos : ∀ s ∈ Ioo a b, 0 < k s) (hint : IntervalIntegrable k volume a b)
    (htot : ∫ s in a..b, k s = 1) :
    ∃ φ : ℝ → ℝ, MapsTo φ (Ioo 0 1) (Ioo a b) ∧ SurjOn φ (Ioo 0 1) (Ioo a b) ∧
      StrictMonoOn φ (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (k (φ t))⁻¹ t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∫ s in a..φ t, k s = t) := by
  set F : ℝ → ℝ := fun s => ∫ r in a..s, k r with hF
  have hint' : ∀ s ∈ Icc a b, IntervalIntegrable k volume a s := fun s hs =>
    hint.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)
  have hFcont : ContinuousOn F (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (f := k) (by rw [← intervalIntegrable_iff']; exact hint)
    rwa [uIcc_of_le hab.le] at this
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hFb : F b = 1 := htot
  have hdiff : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s < s' → F s < F s' := by
    intro s hs s' hs' hss'
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint' s hs)
      ((hint' s hs).symm.trans (hint' s' hs'))
    have hpos' : 0 < ∫ r in s..s', k r := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hint' s hs).symm.trans (hint' s' hs')) (fun x hx => hpos x ⟨?_, ?_⟩) hss'
      · exact lt_of_le_of_lt hs.1 hx.1
      · exact lt_of_lt_of_le hx.2 hs'.2
    simp only [hF]
    linarith
  have hFmono : StrictMonoOn F (Icc a b) := fun s hs s' hs' h => hdiff s hs s' hs' h
  have hex : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo a b, F s = t := by
    intro t ht
    have := intermediate_value_Ioo hab.le hFcont
    rw [hFa, hFb] at this
    exact this ht
  classical
  set φ : ℝ → ℝ := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then Classical.choose (hex t ht) else a
    with hφ
  have hφmem : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ∈ Ioo a b := by
    intro t ht
    simp only [hφ, dite_eq_left ht]
    exact (Classical.choose_spec (hex t ht)).1
  have hFφ : ∀ t ∈ Ioo (0 : ℝ) 1, F (φ t) = t := by
    intro t ht
    simp only [hφ, dite_eq_left ht]
    exact (Classical.choose_spec (hex t ht)).2
  have hmono : StrictMonoOn φ (Ioo 0 1) := by
    intro t ht t' ht' htt'
    by_contra hle
    push Not at hle
    have := hFmono.monotoneOn (Ioo_subset_Icc_self (hφmem t' ht')) (Ioo_subset_Icc_self (hφmem t ht))
      hle
    rw [hFφ t ht, hFφ t' ht'] at this
    linarith
  have hsurj : SurjOn φ (Ioo 0 1) (Ioo a b) := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have h0 : 0 < F s := by rw [← hFa]; exact hdiff a (left_mem_Icc.2 hab.le) s hs' hs.1
    have h1 : F s < 1 := by rw [← hFb]; exact hdiff s hs' b (right_mem_Icc.2 hab.le) hs.2
    refine ⟨F s, ⟨h0, h1⟩, ?_⟩
    have := hFφ (F s) ⟨h0, h1⟩
    exact hFmono.injOn (Ioo_subset_Icc_self (hφmem _ ⟨h0, h1⟩)) hs' this
  have himage : φ '' Ioo 0 1 = Ioo a b := Subset.antisymm (image_subset_iff.2 hφmem) hsurj
  refine ⟨φ, hφmem, hsurj, hmono, fun t ht => ?_, hFφ⟩
  have hcont : ContinuousAt φ t := by
    refine hmono.continuousAt_of_image_mem_nhds (Ioo_mem_nhds ht.1 ht.2) ?_
    rw [himage]
    exact Ioo_mem_nhds (hφmem t ht).1 (hφmem t ht).2
  have hderF : HasDerivAt F (k (φ t)) (φ t) := by
    have hs := hφmem t ht
    refine intervalIntegral.integral_hasDerivAt_right (hint' _ (Ioo_subset_Icc_self hs))
      (hk.stronglyMeasurableAtFilter isOpen_Ioo _ hs) ?_
    exact hk.continuousAt (Ioo_mem_nhds hs.1 hs.2)
  refine hderF.of_local_left_inverse hcont (hpos _ (hφmem t ht)).ne' ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  exact hFφ y hy

end RieszBases
