module

public import RieszBases.Necessity.Cutoff.Positive
public import RieszBases.Necessity.Cutoff.Clip

@[expose] public section

/-!
# Relative bounds from a tracial cutoff

The estimates below need only bimodularity of the expected square at
the chosen cutoff, together with a bound on the right action there.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

noncomputable section

namespace RieszBases.Cutoff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def trim (X : H →L[ℂ] H) := cfc discard X

theorem trim_comm {X Y : H →L[ℂ] H} (h : Commute X Y) : Commute (trim X) Y :=
  h.cfc_real discard

theorem trim_self (X : H →L[ℂ] H) : star (trim X) = trim X :=
  (discard_selfAdjoint X).star_eq

theorem trim_norm (X : H →L[ℂ] H) : ‖trim X‖ ≤ 1 := discard_norm X

theorem star_op_norm (X : H →L[ℂ] H) : ‖star X‖ = ‖X‖ := norm_star _

namespace TraceSpace.Line

variable {F : TraceSpace H} (B : F.Line)

theorem clip_estimate (x c r : F.A) (E : F.A → F.A)
    (hc : 0 ≤ (c : H →L[ℂ] H))
    (hr : (r : H →L[ℂ] H) = trim (c : H →L[ℂ] H))
    (he : E (star x*x) = c)
    (hl : ∀ a, E ((1-r)*a) = (1-r)*E a)
    (hh : ∀ a, E (a*(1-r)) = E a * (1-r)) :
    ‖E (star (x * (1-r)) * (x * (1-r)))‖ ≤ 5 := by
  have hs : star r = r := Subtype.ext (show star (r : H →L[ℂ] H) = _ by
    rw [hr, trim_self])
  rw [star_mul, star_sub, star_one, hs, mul_assoc (1-r), ← mul_assoc (star x), hl, hh, he,
    ← mul_assoc]
  change ‖(1-(r : H →L[ℂ] H)) * (c : H →L[ℂ] H) * (1-(r : H →L[ℂ] H))‖ ≤ _
  rw [hr]
  exact discard_small hc

theorem clip_distance (x c r : F.A) (z : H) (R : H →L[ℂ] H)
    (hc : 0 ≤ (c : H →L[ℂ] H))
    (hr : (r : H →L[ℂ] H) = trim (c : H →L[ℂ] H))
    (hl : ‖F.vec (x*r)‖ ^ 2 = (⟪(c : H →L[ℂ] H) (F.vec r), F.vec r⟫_ℂ).re)
    (hz : ‖R z‖ ≤ ‖F.vec r‖)
    (he : R (F.vec x) = F.vec (x*r)) (hR : ∀ y, ‖R y‖ ≤ ‖y‖) :
    ‖F.vec (x*(1-r)) - z‖ ≤ 3 * ‖F.vec x - z‖ := by
  have hbig : 2 * ‖F.vec r‖ ≤ ‖F.vec (x*r)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, hl, show (2:ℝ)^2 = 4 by norm_num]
    change 4 * ‖(r : H →L[ℂ] H) F.Ω‖ ^ 2 ≤
      (⟪(c : H →L[ℂ] H) ((r : H →L[ℂ] H) F.Ω), (r : H →L[ℂ] H) F.Ω⟫_ℂ).re
    rw [hr]
    exact discard_form hc F.Ω
  have hs : ‖F.vec (x*r)‖ ≤ ‖F.vec x - z‖ + ‖F.vec r‖ := by
    rw [← he]
    refine (norm_le_norm_sub_add _ (R z)).trans (add_le_add ?_ hz)
    rw [← map_sub]
    exact hR _
  rw [mul_sub, mul_one, map_sub, sub_right_comm]
  exact (norm_sub_le _ _).trans (by linarith)

theorem closure_bound (E : F.A → F.A) (he : ∀ x, F.vec (E x) = B.e (F.vec x))
    {z : H} (ha : ∀ ε > 0, ∃ y : F.A, ‖E (star y*y)‖ ≤ 5 ∧ ‖F.vec y - z‖ < ε) :
    z ∈ ball B.pairing F.vec 3 := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨y,h₁,h₂⟩ := ha ε hε
  refine ⟨F.vec y, ⟨y, ?_, rfl⟩, ?_⟩
  · change gauge B.pairing y ≤ 3
    apply le_of_sq_le_sq _ (by norm_num)
    rw [gauge_formula, ← he]
    exact ((E (star y*y) : H →L[ℂ] H).le_opNorm _).trans (by
      rw [F.norm_one, mul_one]
      exact h₁.trans (by norm_num))
  · rwa [dist_comm, dist_eq_norm]

theorem closure_right (E : F.A → F.A) {z : H}
    (ha : ∀ ε > 0, ∃ y : F.A, ‖E (star y*y)‖ ≤ 5 ∧ ‖F.vec y - z‖ < ε)
    (b : F.A) (R : H →L[ℂ] H) (hr : ∀ y, R (F.vec y) = F.vec (y*b))
    (hl : ∀ y, ‖F.vec (y*b)‖^2 = (⟪(E (star y*y) : H →L[ℂ] H) (F.vec b), F.vec b⟫_ℂ).re) :
    ‖R z‖ ≤ 3 * ‖F.vec b‖ := by
  let S := {y : F.A | ‖E (star y*y)‖ ≤ 5}
  have he : z ∈ closure (F.vec '' S) := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨y,h₁,h₂⟩ := ha ε hε
    exact ⟨F.vec y, ⟨y, h₁, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩
  refine (isClosed_le R.continuous.norm continuous_const).closure_subset_iff.mpr ?_ he
  rintro _ ⟨y,hy,rfl⟩
  change ‖R (F.vec y)‖ ≤ 3 * ‖F.vec b‖
  rw [hr]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hl, mul_pow]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [sq ‖F.vec b‖, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact ((E (star y*y) : H →L[ℂ] H).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((show ‖E (star y*y)‖ ≤ 5 from hy).trans
      (by norm_num)) (norm_nonneg _))

end TraceSpace.Line

end RieszBases.Cutoff
