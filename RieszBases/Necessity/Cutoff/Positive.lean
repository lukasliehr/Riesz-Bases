module

public import RieszBases.Necessity.Cutoff.TraceTests

@[expose] public section

/-!
# Positivity of the expected square

The quadratic form of an expected square on tracial vectors is the
squared norm of a single mixed symbol. Hence positivity follows on the
whole Hilbert space by density.
-/

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff.TraceSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (F : TraceSpace H)

theorem tracial_vector (x y : F.A) :
    ⟪F.vec (x*y), F.vec y⟫_ℂ = ⟪F.vec x,F.vec (y*star y)⟫_ℂ := by
  rw [F.inner_vec, F.inner_vec, star_mul, mul_assoc]
  rw [F.trace_vec (star y)]
  simp only [mul_assoc]

theorem square_vector (x y : F.A) :
    ⟪F.vec (x*y), F.vec (x*y)⟫_ℂ = ⟪F.vec (star x*x),F.vec (y*star y)⟫_ℂ := by
  rw [← tracial_vector, mul_assoc, F.rotate_left (star x) (x*y) y, star_star]

namespace Line

variable {F} (B : F.Line)

theorem norm_sq_of_fixed {x c : F.A} (he : F.vec c = B.e (F.vec (star x*x)))
    (y : F.A) (hy : B.e (F.vec (y*star y)) = F.vec (y*star y)) :
    ‖F.vec (x*y)‖^2 = (⟪(c : H →L[ℂ] H) (F.vec y), F.vec y⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), F.square_vector]
  change (⟪_, _⟫_ℂ).re = (⟪F.vec (c*y), F.vec y⟫_ℂ).re
  rw [F.tracial_vector, he]
  have h := B.proj.isSelfAdjoint
  exact congrArg Complex.re (by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, h.star_eq, hy])

theorem square_positive (hd : DenseRange F.vec) {x c : F.A}
    (he : F.vec c = B.e (F.vec (star x*x))) : 0 ≤ (c : H →L[ℂ] H) := by
  let T := (c : H →L[ℂ] H)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  let P (u : H) := ⟪T u,u⟫_ℂ
  have hc : Continuous P := T.continuous.inner continuous_id
  have hs : IsClosed {u | ((P u).re : ℂ) = P u ∧ 0 ≤ (P u).re} :=
    (isClosed_eq (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hc)) hc).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hc))
  refine hd.induction ?_ hs
  rintro _ ⟨y,rfl⟩
  let u := B.bracket (star y) x
  have h : P (F.vec y) = ⟪u,u⟫_ℂ := by
    change ⟪F.vec (c*y),F.vec y⟫_ℂ = _
    unfold u
    rw [F.tracial_vector, he, B.bracket_inner, star_star, B.e_inner]
  change (↑(P (F.vec y)).re : ℂ) = P (F.vec y) ∧ 0 ≤ (P (F.vec y)).re
  rw [h]
  exact ⟨Complex.conj_eq_iff_re.mp (inner_conj_symm _ _),
    (sq_nonneg ‖u‖).trans_eq (norm_sq_eq_re_inner (𝕜 := ℂ) u)⟩

end Line

end RieszBases.Cutoff.TraceSpace
