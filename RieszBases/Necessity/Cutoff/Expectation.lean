module

public import RieszBases.Necessity.Cutoff.Pack

@[expose] public section

/-!
# Projection onto a line-invariant algebra

Discrete spectral averages preserve the right-orbit bound. Thus projection
sends every bounded vector to a bounded vector, and this includes the
joint fixed projection for a transverse pair of lines.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Suspension.Data

open Cutoff

set_option maxHeartbeats 200000

local notation "E^" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (D : Data n)

def lineSpace (v : E^2) : D.finite.Line where
  act t := D.action (t • v)
  iso t x := (congrArg norm (D.vec_action (t • v) x)).trans (D.norm_twist _ _ _)
  e := D.fixed v
  proj := D.fixed_proj v
  fixed := D.fixed_Ω v
  mean x := (D.average_fixed v (D.finite.vec x)).congr fun k =>
    congrArg (avg k) (funext fun t => (D.vec_action (t • v) x).symm)

theorem right_avg (T : D.W →L[ℂ] D.W) (f : ℝ → D.W) (k : ℕ) :
    T (avg k f) = avg k (fun t => T (f t)) := by simp only [avg, map_smul, map_sum]

private theorem limit_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : ℝ → H} {z : H} (h : Tendsto (fun n => avg n f) atTop (𝓝 z))
    (T : H →L[ℂ] H) {C : ℝ} (hb : ∀ t, ‖T (f t)‖ ≤ C) : ‖T z‖ ≤ C := by
  refine le_of_tendsto (((T.continuous.tendsto _).comp h).norm) (Eventually.of_forall fun k => ?_)
  simpa only [Function.comp_apply, avg, map_smul, map_sum] using
    (avg_norm_le (f := fun t => T (f t)) hb k)

theorem right_vec (a b : D.algebra) :
    D.right b (D.finite.vec a) = D.finite.vec (a*b) :=
  D.right_mul_Ω b.property a.property

theorem right_vec_bound (a b : D.algebra) :
    ‖D.right b (D.finite.vec a)‖ ≤ ‖a‖ * ‖D.finite.vec b‖ :=
  (congrArg norm (D.right_vec a b)).le.trans (D.finite.mul_le a b)

theorem exists_vec {z : D.W} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : D.algebra, ‖D.right x z‖ ≤ C * ‖D.finite.vec x‖) :
    ∃ y : D.algebra, D.finite.vec y = z ∧ ‖y‖ ≤ C := by
  exact (D.exists_left (z := z) (C := C) hC h).elim fun T ht =>
    ⟨⟨T,ht.1⟩, ht.2.1, ht.2.2⟩

theorem action_bound (v : E^2) (x y : D.algebra) :
    ‖D.right y (D.finite.vec (D.action v x))‖ ≤ ‖x‖ * ‖D.finite.vec y‖ :=
  (D.right_vec_bound (D.action v x) y).trans
    (mul_le_mul_of_nonneg_right (D.action_norm_le v x) (norm_nonneg (D.finite.vec y)))

theorem fixed_bound (v : E^2) (x y : D.algebra) :
    ‖D.right y (D.fixed v (D.finite.vec x))‖ ≤ ‖x‖ * ‖D.finite.vec y‖ :=
  limit_bound (f := fun t => D.finite.vec (D.action (t • v) x))
    (z := D.fixed v (D.finite.vec x)) ((D.lineSpace v).mean x) (D.right y)
    (fun t => D.action_bound (t • v) x y)

theorem fixed_exists (v : E^2) (x : D.algebra) :
    ∃ z : D.algebra, D.finite.vec z = D.fixed v (D.finite.vec x) ∧ ‖z‖ ≤ ‖x‖ :=
  D.exists_vec (norm_nonneg x) (D.fixed_bound v x)

def expect (v : E^2) (x : D.algebra) : D.algebra := (D.fixed_exists v x).choose

theorem vec_expect (v : E^2) (x : D.algebra) :
    D.finite.vec (D.expect v x) = D.fixed v (D.finite.vec x) :=
  (D.fixed_exists v x).choose_spec.1

theorem norm_expect (v : E^2) (x : D.algebra) : ‖D.expect v x‖ ≤ ‖x‖ :=
  (D.fixed_exists v x).choose_spec.2


theorem expect_fixed (v : E^2) (x : D.algebra) :
    D.fixed v (D.finite.vec (D.expect v x)) = D.finite.vec (D.expect v x) := by
  rw [vec_expect]
  exact congrArg (fun T : D.W →L[ℂ] D.W => T (D.finite.vec x))
    (D.fixed_proj v).isIdempotentElem.eq

theorem joint_exists (x : D.algebra) :
    ∃ z : D.algebra, D.finite.vec z = D.joint (D.finite.vec x) ∧ ‖z‖ ≤ ‖x‖ := by
  let v : E^2 := EuclideanSpace.single 0 1
  let w : E^2 := EuclideanSpace.single 1 1
  have he : ∀ z, ⟪v,z⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 → z = 0 := by
    intro z h k
    simp [v, w, EuclideanSpace.inner_single_left] at h k
    ext i
    fin_cases i <;> simp [h,k]
  refine ⟨D.expect v (D.expect w x), ?_, (D.norm_expect v (D.expect w x)).trans (D.norm_expect w x)⟩
  exact (D.vec_expect v (D.expect w x)).trans ((congrArg (D.fixed v) (D.vec_expect w x)).trans
    (congrArg (fun T : D.W →L[ℂ] D.W => T (D.finite.vec x)) (D.fixed_mul_fixed v w he)))

def jointExpect (x : D.algebra) : D.algebra := (D.joint_exists x).choose

theorem vec_jointExpect (x : D.algebra) :
    D.finite.vec (D.jointExpect x) = D.joint (D.finite.vec x) :=
  (D.joint_exists x).choose_spec.1

theorem jointExpect_fixed (x : D.algebra) :
    D.joint (D.finite.vec (D.jointExpect x)) = D.finite.vec (D.jointExpect x) := by
  rw [vec_jointExpect]
  exact congrArg (fun T : D.W →L[ℂ] D.W => T (D.finite.vec x))
    D.joint_proj.isIdempotentElem.eq

end RieszBases.Suspension.Data
