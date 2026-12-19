module

public import Mathlib

@[expose] public section

/-!
# A continuous cutoff for the relative ball

For a positive B the cutoff r(B) is supported on B ≥ 4, with values
one above 5. Thus the discarded part of a bounded approximation must
vanish in the limit whenever its target is contractive on right translates.
-/

open Filter Topology
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

noncomputable section

namespace RieszBases.Cutoff

def discard (x : ℝ) : ℝ := min 1 (max 0 (x-4))

@[fun_prop] theorem continuous_discard : Continuous discard := by unfold discard; fun_prop

theorem discard_mem (x : ℝ) : discard x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem discard_threshold (x : ℝ) : 4 * (discard x * discard x) ≤ discard x * x * discard x := by
  by_cases h : x ≤ 4
  · have he : discard x = 0 := by simp [discard, max_eq_left (sub_nonpos.mpr h)]
    simp [he]
  nlinarith only [mul_nonneg (sq_nonneg (discard x)) (show 0 ≤ x-4 by linarith)]

theorem discard_bound {x : ℝ} (hx : 0 ≤ x) : ‖(1-discard x)*x*(1-discard x)‖ ≤ 5 := by
  by_cases h : 5 ≤ x
  · have he : discard x = 1 := min_eq_left ((le_max_right _ _).trans' (by linarith))
    simp [he]
  have h₁ : 0 ≤ 1 - discard x := sub_nonneg.mpr (discard_mem x).2
  have h₂ : 1 - discard x ≤ 1 := sub_le_self _ (discard_mem x).1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) h₂).trans
    ((mul_le_of_le_one_left hx h₂).trans (not_le.mp h).le)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : H →L[ℂ] H}

theorem discard_norm (B : H →L[ℂ] H) : ‖cfc discard B‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun x _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (discard_mem x).1]
    exact (discard_mem x).2

theorem discard_selfAdjoint (B : H →L[ℂ] H) : IsSelfAdjoint (cfc discard B) :=
  cfc_predicate _ _

theorem discard_large (hB : 0 ≤ B) :
    (4:ℝ) • (cfc discard B * cfc discard B) ≤ cfc discard B * B * cfc discard B := by
  have he : IsSelfAdjoint B := hB.isSelfAdjoint
  have h := (cfc_le_iff (fun t => 4 * (discard t * discard t))
    (fun t => discard t * t * discard t) B).mpr fun t _ => discard_threshold t
  rw [cfc_const_mul (4:ℝ) (fun t => discard t * discard t) B,
    cfc_mul discard discard B, cfc_mul (fun t => discard t * t) discard B,
    cfc_mul discard (fun t => t) B, cfc_id' ℝ B] at h
  exact h

theorem discard_small (hB : 0 ≤ B) :
    ‖(1-cfc discard B) * B * (1-cfc discard B)‖ ≤ 5 := by
  have he : IsSelfAdjoint B := hB.isSelfAdjoint
  have h : ‖cfc (fun x => (1-discard x)*x*(1-discard x)) B‖ ≤ 5 :=
    norm_cfc_le (by norm_num) fun x hx => discard_bound (spectrum_nonneg_of_nonneg hB hx)
  rw [cfc_mul (fun x => (1-discard x)*x) (fun x => 1-discard x) B,
    cfc_mul (fun x => 1-discard x) (fun x => x) B, cfc_id' ℝ B,
    cfc_sub (fun _ => 1) discard B, cfc_const_one ℝ B] at h
  exact h

theorem discard_form (hB : 0 ≤ B) (x : H) :
    4 * ‖cfc discard B x‖ ^ 2 ≤
      (⟪B (cfc discard B x), cfc discard B x⟫_ℂ).re := by
  let r := cfc discard B
  have he := (ContinuousLinearMap.le_def.mp (discard_large hB))
  have hs : ContinuousLinearMap.adjoint r = r :=
    (ContinuousLinearMap.star_eq_adjoint r).symm.trans (discard_selfAdjoint _).star_eq
  have h := ((ContinuousLinearMap.isPositive_iff_complex _).mp he x).2
  change 0 ≤ (⟪r (B (r x)) - (4:ℝ) • r (r x),x⟫_ℂ).re at h
  have h₁ (y : H) : ⟪r y,x⟫_ℂ = ⟪y,r x⟫_ℂ := by
    conv_rhs => rw [← hs]
    exact (ContinuousLinearMap.adjoint_inner_right r y x).symm
  rw [inner_sub_left, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, h₁, h₁,
    Complex.sub_re, Complex.re_ofReal_mul] at h
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact sub_nonneg.mp h

end RieszBases.Cutoff
