module

public import Mathlib

@[expose] public section

/-!
# Riesz sequences, Bessel families and frames in Hilbert spaces

For a family `f : ι → H` in a complex Hilbert space we use finite-sum Riesz bounds
(`UpperRiesz`, `LowerRiesz`), as in `Challenge.lean`. From an upper bound we get the Bessel
inequality and the analysis operator `x ↦ (⟪f i, x⟫)ᵢ ∈ ℓ²(ι)`; from a lower bound and dense
span we get the lower frame bound; a lower frame bound gives dense span.
-/

open scoped InnerProductSpace ComplexConjugate
open Finset Filter Topology Submodule

namespace RieszBases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}

/-- Upper Riesz bound `β` for finite sums. -/
def UpperRiesz (f : ι → H) (β : ℝ) : Prop :=
  ∀ (S : Finset ι) (c : ι → ℂ), ‖∑ i ∈ S, c i • f i‖ ^ 2 ≤ β * ∑ i ∈ S, ‖c i‖ ^ 2

/-- Lower Riesz bound `α` for finite sums. -/
def LowerRiesz (f : ι → H) (α : ℝ) : Prop :=
  ∀ (S : Finset ι) (c : ι → ℂ), α * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ S, c i • f i‖ ^ 2

theorem inner_sum_smul_eq (f : ι → H) (S : Finset ι) (c : ι → ℂ) (x : H) :
    ⟪∑ i ∈ S, c i • f i, x⟫_ℂ = ∑ i ∈ S, conj (c i) * ⟪f i, x⟫_ℂ := by
  rw [sum_inner]
  exact Finset.sum_congr rfl fun i _ => inner_smul_left _ _ _

theorem inner_sum_inner_smul_self (f : ι → H) (S : Finset ι) (x : H) :
    ⟪∑ i ∈ S, ⟪f i, x⟫_ℂ • f i, x⟫_ℂ = ((∑ i ∈ S, ‖⟪f i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_sum_smul_eq]
  push_cast
  exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _

/-- The Bessel inequality from an upper Riesz bound (finite sums). -/
theorem bessel_of_upperRiesz {f : ι → H} {β : ℝ} (hβ0 : 0 ≤ β) (hβ : UpperRiesz f β) (x : H)
    (S : Finset ι) : ∑ i ∈ S, ‖⟪f i, x⟫_ℂ‖ ^ 2 ≤ β * ‖x‖ ^ 2 := by
  set s := ∑ i ∈ S, ‖⟪f i, x⟫_ℂ‖ ^ 2 with hs
  have hs0 : 0 ≤ s := sum_nonneg fun i _ => sq_nonneg _
  set g := ∑ i ∈ S, ⟪f i, x⟫_ℂ • f i with hg
  have h1 : s = ‖⟪g, x⟫_ℂ‖ := by
    rw [hg, inner_sum_inner_smul_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  have h2 : ‖g‖ ^ 2 ≤ β * s := hβ S (fun i => ⟪f i, x⟫_ℂ)
  have h3 : s ≤ ‖g‖ * ‖x‖ := h1 ▸ norm_inner_le_norm g x
  have h4 : s ^ 2 ≤ β * s * ‖x‖ ^ 2 := by
    calc s ^ 2 ≤ (‖g‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hs0 h3 2
      _ = ‖g‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ β * s * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  rcases hs0.lt_or_eq with hpos | hzero
  · have : s * s ≤ s * (β * ‖x‖ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  · rw [← hzero]; positivity

theorem summable_inner_sq {f : ι → H} {β : ℝ} (hβ0 : 0 ≤ β) (hβ : UpperRiesz f β) (x : H) :
    Summable fun i => ‖⟪f i, x⟫_ℂ‖ ^ 2 :=
  summable_of_sum_le (fun _ => sq_nonneg _) (bessel_of_upperRiesz hβ0 hβ x)

theorem tsum_inner_sq_le {f : ι → H} {β : ℝ} (hβ0 : 0 ≤ β) (hβ : UpperRiesz f β) (x : H) :
    ∑' i, ‖⟪f i, x⟫_ℂ‖ ^ 2 ≤ β * ‖x‖ ^ 2 :=
  (summable_inner_sq hβ0 hβ x).tsum_le_of_sum_le (bessel_of_upperRiesz hβ0 hβ x)

theorem memℓp_inner {f : ι → H} {β : ℝ} (hβ0 : 0 ≤ β) (hβ : UpperRiesz f β) (x : H) :
    Memℓp (fun i => ⟪f i, x⟫_ℂ) 2 := by
  refine memℓp_gen ?_
  have : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [this, Real.rpow_natCast]
  exact summable_inner_sq hβ0 hβ x

/-- The analysis operator `x ↦ (⟪f i, x⟫)ᵢ`. -/
noncomputable def analysis (f : ι → H) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : UpperRiesz f β) :
    H →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => ⟪f i, x⟫_ℂ, memℓp_inner hβ0 hβ x⟩
      map_add' := fun x y => by
        ext i
        show ⟪f i, x + y⟫_ℂ = ⟪f i, x⟫_ℂ + ⟪f i, y⟫_ℂ
        exact inner_add_right _ _ _
      map_smul' := fun a x => by
        ext i
        show ⟪f i, a • x⟫_ℂ = a • ⟪f i, x⟫_ℂ
        rw [inner_smul_right, smul_eq_mul] }
    (Real.sqrt β) fun x => by
      set F : lp (fun _ : ι => ℂ) 2 := ⟨fun i => ⟪f i, x⟫_ℂ, memℓp_inner hβ0 hβ x⟩
      have hF : ‖F‖ ^ 2 = ∑' i, ‖⟪f i, x⟫_ℂ‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) F
        have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
        simp_rw [h2, Real.rpow_natCast] at h
        exact h
      have hle : ‖F‖ ^ 2 ≤ (Real.sqrt β * ‖x‖) ^ 2 := by
        rw [hF, mul_pow, Real.sq_sqrt hβ0]
        exact tsum_inner_sq_le hβ0 hβ x
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

theorem analysis_apply (f : ι → H) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : UpperRiesz f β) (x : H) (i : ι) :
    (analysis f hβ0 hβ x : ι → ℂ) i = ⟪f i, x⟫_ℂ := rfl

theorem norm_analysis_sq (f : ι → H) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : UpperRiesz f β) (x : H) :
    ‖analysis f hβ0 hβ x‖ ^ 2 = ∑' i, ‖⟪f i, x⟫_ℂ‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (analysis f hβ0 hβ x)
  have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h2, Real.rpow_natCast] at h
  exact h

/-- On the span of a family with lower Riesz bound `α`, the frame inequality holds. -/
theorem frame_lower_of_mem_span {f : ι → H} {α β : ℝ} (hα0 : 0 < α) (hα : LowerRiesz f α)
    (hβ0 : 0 ≤ β) (hβ : UpperRiesz f β) {x : H} (hx : x ∈ span ℂ (Set.range f)) :
    α * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪f i, x⟫_ℂ‖ ^ 2 := by
  classical
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
  set S := c.support
  have hxS : (c.sum fun i a => a • f i) = ∑ i ∈ S, c i • f i := rfl
  rw [hxS]
  set x := ∑ i ∈ S, c i • f i with hxdef
  set C := ∑ i ∈ S, ‖c i‖ ^ 2
  set A := ∑ i ∈ S, ‖⟪f i, x⟫_ℂ‖ ^ 2
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => sq_nonneg _
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => sq_nonneg _
  have hlow : α * C ≤ ‖x‖ ^ 2 := hα S c
  -- ‖x‖² = Re ⟪x, x⟫ ≤ ∑ ‖c i‖ ‖⟪f i, x⟫‖ ≤ √C √A
  have hxx : ‖x‖ ^ 2 ≤ Real.sqrt C * Real.sqrt A := by
    have h1 : ‖x‖ ^ 2 = ‖⟪x, x⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp [Complex.norm_real]
    rw [h1]
    conv_lhs => rw [show ⟪x, x⟫_ℂ = ⟪∑ i ∈ S, c i • f i, x⟫_ℂ from rfl]
    rw [inner_sum_smul_eq]
    calc ‖∑ i ∈ S, conj (c i) * ⟪f i, x⟫_ℂ‖ ≤ ∑ i ∈ S, ‖c i‖ * ‖⟪f i, x⟫_ℂ‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          rw [norm_mul, Complex.norm_conj]
      _ ≤ Real.sqrt C * Real.sqrt A := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hfin : α * ‖x‖ ^ 2 ≤ A := by
    rcases (sq_nonneg ‖x‖).lt_or_eq with hpos | hzero
    · -- ‖x‖⁴ ≤ C A and α C ≤ ‖x‖²
      have h4 : (‖x‖ ^ 2) ^ 2 ≤ C * A := by
        calc (‖x‖ ^ 2) ^ 2 ≤ (Real.sqrt C * Real.sqrt A) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hxx 2
          _ = C * A := by rw [mul_pow, Real.sq_sqrt hC0, Real.sq_sqrt hA0]
      have : ‖x‖ ^ 2 * (α * ‖x‖ ^ 2) ≤ ‖x‖ ^ 2 * A := by nlinarith
      exact le_of_mul_le_mul_left this hpos
    · rw [← hzero]; simpa using hA0
  exact hfin.trans ((summable_inner_sq hβ0 hβ x).sum_le_tsum S (fun i _ => sq_nonneg _))

/-- The lower frame bound of a Riesz basis (Lemma `lem:synthesis`(3)). -/
theorem frame_lower {f : ι → H} {α β : ℝ} (hα0 : 0 < α) (hα : LowerRiesz f α)
    (hβ0 : 0 ≤ β) (hβ : UpperRiesz f β) (hd : Dense (span ℂ (Set.range f) : Set H)) (x : H) :
    α * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪f i, x⟫_ℂ‖ ^ 2 := by
  have hcl : IsClosed {x : H | α * ‖x‖ ^ 2 ≤ ‖analysis f hβ0 hβ x‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : (span ℂ (Set.range f) : Set H) ⊆ {x : H | α * ‖x‖ ^ 2 ≤ ‖analysis f hβ0 hβ x‖ ^ 2} :=
    fun y hy => by
      show α * ‖y‖ ^ 2 ≤ ‖analysis f hβ0 hβ y‖ ^ 2
      rw [norm_analysis_sq]
      exact frame_lower_of_mem_span hα0 hα hβ0 hβ hy
  have := hcl.closure_subset_iff.2 hsub (hd.closure_eq ▸ Set.mem_univ x)
  simpa [norm_analysis_sq] using this

/-- A positive lower frame bound forces the span to be dense (Lemma `lem:criteria`(1)). -/
theorem dense_span_of_frame_lower [CompleteSpace H] {f : ι → H} {α : ℝ} (hα0 : 0 < α)
    (hfr : ∀ x, α * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪f i, x⟫_ℂ‖ ^ 2) :
    Dense (span ℂ (Set.range f) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  have h0 : ∀ i, ⟪f i, x⟫_ℂ = 0 := fun i =>
    Submodule.inner_right_of_mem_orthogonal (subset_span (Set.mem_range_self i)) hx
  have := hfr x
  simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero]
    at this
  have hx2 : ‖x‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg x])

end RieszBases
