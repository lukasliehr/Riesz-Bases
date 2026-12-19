module

public import RieszBases.Necessity.Cutoff.TraceSpace
public import RieszBases.Necessity.Cutoff.Relative

@[expose] public section

/-!
# The relative tests from the finite algebra

A flow compatible with the expected inner product realizes the required
stationary symbol orbits directly. In the suspension such a flow consists
of an automorphism commuting with the expectation and multiplication on
the left by a unitary.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff.TraceSpace.Line

variable {H J A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] [CompleteSpace H] {F : TraceSpace H} (B : F.Line)

def test (f : F.A) : H →L[ℂ] H := B.e * (star f : F.A)

theorem test_apply (f : F.A) (x : H) :
    B.test f x = B.e (star (f : H →L[ℂ] H) x) := rfl

theorem test_vec (f x : F.A) : B.test f (F.vec x) = B.e (F.vec (star f * x)) := rfl

def relative : Relative H F.A (Symbols H) where
  p := B.pairing
  ι := F.vec
  bound := B.vec_le_gauge
  tests := Set.range B.test

theorem null_iff (x : ℕ → H) :
    B.relative.Null x ↔ (∃ M, ∀ n, x n ∈ ball B.pairing F.vec M) ∧
      ∀ f, Tendsto (fun n => B.test f (x n)) atTop (𝓝 0) := by
  simp only [Relative.Null, relative, Set.forall_mem_range]

theorem left_preserves (f : F.A) : B.relative.Preserves (f : H →L[ℂ] H) := by
  intro x hx
  obtain ⟨⟨M, hM⟩, hv⟩ := (B.null_iff x).mp hx
  refine (B.null_iff _).mpr ⟨⟨‖f‖ * M, fun n => ?_⟩, fun g => ?_⟩
  · refine map_mem_closure (f : H →L[ℂ] H).continuous (hM n) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨f*y, (B.gauge_mul _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)), rfl⟩
  · refine (hv (star f * g)).congr fun n => ?_
    change B.e (star (star (f : H →L[ℂ] H) * (g : H →L[ℂ] H)) (x n)) =
      B.e (star (g : H →L[ℂ] H) ((f : H →L[ℂ] H) (x n)))
    rw [star_mul, star_star]
    rfl

structure Motion (d : Model H J A) where
  T : ℝ → F.A →ₗ[ℂ] F.A
  diag : ∀ s x, d.Acts (F.vec x) (F.vec (T s x)) (fun b => phase (s*b))
  dense : DenseRange F.vec
  faithful : Function.Injective F.vec
  preserve : ∀ s f x g y,
    ⟪B.test (T s f) (F.vec (T s x)), B.test (T s g) (F.vec (T s y))⟫_ℂ =
    ⟪B.test f (F.vec x), B.test g (F.vec y)⟫_ℂ


namespace Motion

variable {B} {d : Model H J A} (m : B.Motion d)

theorem isometry (s : ℝ) (x : F.A) :
    gauge B.pairing (m.T s x) = gauge B.pairing x := by
  apply (sq_eq_sq₀ (gauge_nonneg _ _) (gauge_nonneg _ _)).mp
  rw [gauge_formula, gauge_formula]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact congrArg RCLike.re (m.preserve s x x x x)

def orbit : Orbit B.pairing F.vec d where
  T := m.T
  bound t x := (m.isometry t x).le
  diag := m.diag

theorem realize (s : ℝ) (x : F.A) : d.flow s (F.vec x) = F.vec (m.T s x) :=
  m.orbit.flow_realize _ _

theorem mul (s t : ℝ) (x : F.A) : m.T (s+t) x = m.T s (m.T t x) := by
  apply m.faithful
  rw [← realize, ← realize, ← realize, Model.flow_add]

theorem cancel (s : ℝ) (x : F.A) : m.T s (m.T (-s) x) = x := by
  apply m.faithful
  rw [← realize, ← realize, ← Model.flow_add, add_neg_cancel, Model.flow_zero]

theorem test_inner (f x y : F.A) (s : ℝ) :
    ⟪B.test (m.T (-s) f) (F.vec x), B.test (m.T (-s) f) (F.vec y)⟫_ℂ =
    ⟪B.test f (d.flow s (F.vec x)), B.test f (d.flow s (F.vec y))⟫_ℂ := by
  rw [← m.preserve s, m.cancel, m.realize, m.realize]

def station (f : F.A) : Test B.pairing F.vec d where
  L := B.test f
  v s := B.bracket (m.T (-s) f) (m.T (-s) f)
  stat s t u := by
    simp only [bracket_inner, neg_add_rev, m.mul]
    exact m.preserve (-u) _ _ _ _
  link s x y := by
    change ⟪B.bracket _ _, B.bracket _ _⟫_ℂ = _
    rw [bracket_inner]
    exact m.test_inner f x y s

theorem test_norm (f : F.A) (s : ℝ) (x : H) :
    ‖B.test f (d.flow s x)‖ = ‖B.test (m.T (-s) f) x‖ := by
  have he : (fun y : H => ‖B.test f (d.flow s y)‖) = fun y => ‖B.test (m.T (-s) f) y‖ := by
    apply m.dense.equalizer (by fun_prop) (by fun_prop)
    funext y
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg RCLike.re (m.test_inner f y y s).symm
  exact congrFun he x

def compatible : B.relative.Compatible d where
  orbit := m.orbit
  test := by
    rintro _ ⟨f, rfl⟩
    exact ⟨m.station f, rfl, fun s => ⟨_, ⟨m.T (-s) f, rfl⟩, m.test_norm f s⟩⟩

end Motion

end RieszBases.Cutoff.TraceSpace.Line
