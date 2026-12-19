module

public import RieszBases.Necessity.Cutoff.Symbols

@[expose] public section

/-!
# A finite represented algebra and its line averages

The symbol [x,y] is represented by the bounded function
t ↦ x αₜ(y*) Ω. Traciality and the mean ergodic formula compute its
inner product. This replaces positivity of block matrices and the
construction of a completed tensor product.
-/

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

structure TraceSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  A : StarSubalgebra ℂ (H →L[ℂ] H)
  Ω : H
  norm_one : ‖Ω‖ = 1
  trace : ∀ a ∈ A, ∀ b ∈ A, ⟪Ω, a (b Ω)⟫_ℂ = ⟪Ω, b (a Ω)⟫_ℂ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TraceSpace

variable (F : TraceSpace H)

def vec : F.A →ₗ[ℂ] H where
  toFun x := (x : H →L[ℂ] H) F.Ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem vec_one : F.vec 1 = F.Ω := rfl

theorem vec_mul (x y : F.A) : F.vec (x*y) = (x : H →L[ℂ] H) (F.vec y) := rfl

theorem rotate_left (x y z : F.A) :
    ⟪F.vec (x*y), F.vec z⟫_ℂ = ⟪F.vec y, F.vec (star x * z)⟫_ℂ := by
  rw [vec_mul, vec_mul]
  change _ = ⟪F.vec y, star (x : H →L[ℂ] H) (F.vec z)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem inner_vec (x y : F.A) :
    ⟪F.vec x, F.vec y⟫_ℂ = ⟪F.Ω, F.vec (star x * y)⟫_ℂ := by
  simpa only [mul_one, vec_one] using F.rotate_left x 1 y

theorem trace_vec (x y : F.A) :
    ⟪F.Ω, F.vec (x*y)⟫_ℂ = ⟪F.Ω, F.vec (y*x)⟫_ℂ :=
  F.trace _ x.property _ y.property

theorem inner_star (x y : F.A) :
    ⟪F.vec (star x), F.vec (star y)⟫_ℂ = ⟪F.vec y, F.vec x⟫_ℂ := by
  rw [inner_vec, inner_vec, star_star, trace_vec]

theorem norm_star (x : F.A) : ‖F.vec (star x)‖ = ‖F.vec x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), F.inner_star]

theorem mul_le (x y : F.A) : ‖F.vec (x*y)‖ ≤ ‖x‖ * ‖F.vec y‖ :=
  (x : H →L[ℂ] H).le_opNorm _

theorem mul_right_le (x y : F.A) : ‖F.vec (x*y)‖ ≤ ‖y‖ * ‖F.vec x‖ := by
  rw [← F.norm_star (x*y), star_mul]
  exact (F.mul_le _ _).trans (by rw [F.norm_star, _root_.norm_star])

structure Line where
  act : ℝ → F.A ≃⋆ₐ[ℂ] F.A
  iso : ∀ t x, ‖F.vec (act t x)‖ = ‖F.vec x‖
  e : H →L[ℂ] H
  proj : IsStarProjection e
  fixed : e F.Ω = F.Ω
  mean : ∀ x, Tendsto (fun n => avg n (fun t => F.vec (act t x))) atTop (𝓝 (e (F.vec x)))

namespace Line

variable {F} (B : F.Line)

theorem e_inner (x y : H) : ⟪B.e x, B.e y⟫_ℂ = ⟪B.e x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    B.proj.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, B.proj.isIdempotentElem.eq]

def raw (x y : F.A) : SamplesSpace H :=
  ⟨fun t => F.vec (x * B.act t (star y)),
    ‖x‖ * ‖F.vec y‖, fun t => (F.mul_le x _).trans (by rw [B.iso, F.norm_star])⟩

theorem raw_apply (x y : F.A) (t : ℝ) :
    (B.raw x y).run t = F.vec (x * B.act t (star y)) := rfl

theorem raw_inner (x y z w : F.A) (t : ℝ) :
    ⟪(B.raw x y).run t, (B.raw z w).run t⟫_ℂ =
      ⟪F.vec (B.act t (star y * w)), F.vec (star x * z)⟫_ℂ := by
  simp only [raw_apply, F.inner_vec, star_mul, star_star, map_mul, map_star]
  rw [← mul_assoc, ← mul_assoc, F.trace_vec]
  simp only [mul_assoc]

def bracket (x y : F.A) : Symbols H := SeparationQuotient.mk (B.raw x y)

omit [CompleteSpace H] in
theorem avg_inner_left (n : ℕ) (f : ℝ → H) (x : H) :
    avg n (fun t => ⟪f t,x⟫_ℂ) = ⟪avg n f,x⟫_ℂ := by
  simp only [avg, inner_smul_left, map_inv₀, map_natCast, sum_inner, smul_eq_mul]

theorem bracket_inner (x y z w : F.A) :
    ⟪B.bracket x y, B.bracket z w⟫_ℂ =
      ⟪B.e (F.vec (star y * w)), B.e (F.vec (star x * z))⟫_ℂ := by
  rw [e_inner]
  refine symbol_inner (x := B.raw x y) (y := B.raw z w) ?_
  simp_rw [raw_inner, avg_inner_left]
  exact (B.mean _).inner tendsto_const_nhds

theorem bracket_norm (x : F.A) :
    ‖B.bracket x x‖ = ‖B.e (F.vec (star x*x))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), bracket_inner]


theorem raw_add_left (x y z : F.A) :
    B.raw (x+y) z = B.raw x z + B.raw y z := by
  ext t
  simp only [SamplesSpace.run_add, raw_apply, add_mul, map_add]

theorem raw_add_right (x y z : F.A) :
    B.raw x (y+z) = B.raw x y + B.raw x z := by
  ext t
  simp only [SamplesSpace.run_add, raw_apply, star_add, map_add, mul_add]

theorem raw_smul (a b : ℂ) (x y : F.A) :
    B.raw (a • x) (b • y) = (a * conj b) • B.raw x y := by
  ext t
  simp only [SamplesSpace.run_smul, raw_apply, star_smul, Complex.star_def, map_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm]

theorem bracket_mixed (x y : F.A) :
    ‖B.bracket x y‖ ^ 2 ≤ ‖B.bracket x x‖ * ‖B.bracket y y‖ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), bracket_inner, bracket_norm, bracket_norm,
    mul_comm]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

def pairing : CircleCut.Pairing F.A (Symbols H) where
  op := B.bracket
  addL x y z := by rw [bracket, raw_add_left]; rfl
  addR x y z := by rw [bracket, raw_add_right]; rfl
  scalar a b x y := by rw [bracket, raw_smul]; rfl
  estimate := B.bracket_mixed

theorem gauge_formula (x : F.A) :
    gauge B.pairing x ^ 2 = ‖B.e (F.vec (star x*x))‖ :=
  (gauge_sq _ _).trans (B.bracket_norm _)

theorem vec_le_gauge (x : F.A) : ‖F.vec x‖ ≤ gauge B.pairing x := by
  refine le_of_sq_le_sq ?_ (gauge_nonneg _ _)
  rw [gauge_formula, norm_sq_eq_re_inner (𝕜 := ℂ), F.inner_vec]
  have he : ⟪F.Ω, B.e (F.vec (star x * x))⟫_ℂ = ⟪F.Ω, F.vec (star x * x)⟫_ℂ := by
    simpa only [B.fixed] using B.e_inner F.Ω (F.vec (star x*x))
  rw [← he]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [F.norm_one, one_mul]))


private theorem sq_limit (x y : F.A) :
    Tendsto (fun n => (avg n (fun t =>
      ⟪(B.raw x y).run t, (B.raw x y).run t⟫_ℂ)).re)
      (hyperfilter ℕ) (𝓝 (‖B.bracket x y‖ ^ 2)) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact (Complex.continuous_re.tendsto _).comp ((B.raw x y).tendsto_pair (B.raw x y))

private theorem avg_le (u v : ℝ → ℂ) (C : ℝ)
    (h : ∀ t, (u t).re ≤ C * (v t).re) (n : ℕ) :
    (avg n u).re ≤ C * (avg n v).re := by
  simp only [avg, smul_eq_mul, ← div_eq_inv_mul, Complex.div_natCast_re,
    Complex.re_sum, ← mul_div_assoc, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right (h _)
    (Nat.cast_nonneg (count n) : (0:ℝ) ≤ count n)

theorem bracket_mul_le (x y z : F.A) :
    ‖B.bracket (x*y) z‖ ^ 2 ≤ ‖x‖^2 * ‖B.bracket y z‖^2 := by
  refine le_of_tendsto_of_tendsto' (B.sq_limit _ _) ((B.sq_limit _ _).const_mul _) ?_
  intro n
  apply avg_le
  intro t
  change RCLike.re (K := ℂ) ⟪_, _⟫_ℂ ≤ ‖x‖^2 * RCLike.re (K := ℂ) ⟪_, _⟫_ℂ
  rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner, raw_apply, raw_apply, mul_assoc,
    ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.mul_le _ _) _

theorem gauge_mul (x y : F.A) :
    gauge B.pairing (x*y) ≤ ‖x‖ * gauge B.pairing y := by
  have he := (B.bracket_mul_le x y (x*y)).trans
    (mul_le_mul_of_nonneg_left (B.bracket_mixed y (x*y)) (sq_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (gauge_nonneg _ _))
  rw [mul_pow, gauge_sq, gauge_sq]
  change ‖B.bracket (x*y) (x*y)‖ ≤ ‖x‖ ^ 2 * ‖B.bracket y y‖
  by_cases h : ‖B.bracket (x*y) (x*y)‖ = 0
  · rw [h]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  rwa [← sq, mul_assoc]

end Line

end TraceSpace

end RieszBases.Cutoff
