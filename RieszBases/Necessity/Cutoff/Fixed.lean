module

public import RieszBases.Necessity.Cutoff.Positive
public import RieszBases.Necessity.Cutoff.CornerWords

@[expose] public section

/-!
# Fixed vectors and the two expectation identities

For two independent directions, projecting a vector fixed in the
second direction onto the first fixed space gives its joint projection.
We use this identity on products and on the corresponding bounded
approximations.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (D : Data n) {v w : E^2}

theorem joint_mul {x y : D.algebra} (hx : D.Joint x) (hy : D.Joint y) :
    D.Joint (x*y) := by
  refine (D.joint_iff_action _).mpr fun t => ?_
  exact ((D.action t).map_mul' x y).trans
    (congrArg₂ (· * ·) ((D.joint_iff_action x).mp hx t) ((D.joint_iff_action y).mp hy t))

theorem fixed_mul {x y : D.algebra} (hx : D.Fixed v x) (hy : D.Fixed v y) :
    D.Fixed v (x*y) := by
  refine (D.fixed_iff_action _ _).mpr fun t => ?_
  exact ((D.action (t • v)).map_mul' x y).trans (congrArg₂ (· * ·)
    ((D.fixed_iff_action v x).mp hx t) ((D.fixed_iff_action v y).mp hy t))

theorem fixed_of_joint {x : D.algebra} (hx : D.Joint x) : D.Fixed v x :=
  (D.fixed_iff_action _ _).mpr fun _ => (D.joint_iff_action _).mp hx _

theorem fixed_comm {x : D.algebra} (hx : D.Fixed v x) :
    Commute (D.fixed v) (x : D.W →L[ℂ] D.W) := by
  refine ContinuousLinearMap.ext fun y => ?_
  let T := (x : D.W →L[ℂ] D.W)
  have he (t : ℝ) : D.twist (t • v) 0 (T y) = T (D.twist (t • v) 0 y) :=
    congrArg (fun U : D.W →L[ℂ] D.W => U y)
      ((D.commute_action_iff _ _).mpr ((D.fixed_iff_action _ _).mp hx t)).eq
  refine tendsto_nhds_unique (D.average_fixed v (T y))
    (((T.continuous.tendsto _).comp (D.average_fixed v y)).congr ?_)
  intro k
  simp only [Function.comp_apply, D.right_avg, he]

theorem right_fixed_comm {x : D.algebra} (hx : D.Fixed v x) :
    Commute (D.fixed v) (D.right x) := by
  refine ContinuousLinearMap.ext fun y => ?_
  have he (t : ℝ) : D.twist (t • v) 0 (D.right x y) = D.right x (D.twist (t • v) 0 y) :=
    congrArg (fun U : D.W →L[ℂ] D.W => U y)
      (D.right_commute_translate _ ((D.fixed_iff_action _ _).mp hx t)).eq.symm
  refine tendsto_nhds_unique (D.average_fixed v (D.right x y))
    ((((D.right x).continuous.tendsto _).comp (D.average_fixed v y)).congr ?_)
  intro k
  simp only [Function.comp_apply, D.right_avg, he]


theorem expect_mul_left {x : D.algebra} (hx : D.Fixed v x) (y : D.algebra) :
    D.expect v (x*y) = x * D.expect v y := by
  apply D.finite_faithful
  exact (D.vec_expect v (x*y)).trans
    ((congrArg (fun U : D.W →L[ℂ] D.W => U (D.finite.vec y)) (D.fixed_comm hx).eq).trans
      (congrArg (x : D.W →L[ℂ] D.W) (D.vec_expect v y).symm))

theorem expect_mul_right {y : D.algebra} (hy : D.Fixed v y) (x : D.algebra) :
    D.expect v (x*y) = D.expect v x * y := by
  apply D.finite_faithful
  have he (z : D.algebra) : D.finite.vec (z*y) = D.right y (D.finite.vec z) :=
    (D.right_vec z y).symm
  exact (D.vec_expect v (x*y)).trans ((congrArg (D.fixed v) (he x)).trans
    ((congrArg (fun U : D.W →L[ℂ] D.W => U (D.finite.vec x)) (D.right_fixed_comm hy).eq).trans
      ((congrArg (D.right y) (D.vec_expect v x).symm).trans (D.right_vec (D.expect v x) y))))

theorem joint_as_fixed (hind : ∀ z, ⟪v,z⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 → z = 0)
    {z : D.W} (hz : D.fixed w z = z) : D.fixed v z = D.joint z :=
  (congrArg (D.fixed v) hz).symm.trans
    (congrArg (fun T : D.W →L[ℂ] D.W => T z) (D.fixed_mul_fixed _ _ hind))

theorem expect_joint (hind : ∀ z, ⟪v,z⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 → z = 0)
    {x : D.algebra} (hx : D.Fixed w x) : D.expect v x = D.jointExpect x := by
  apply D.finite_faithful
  exact (D.vec_expect v x).trans ((D.joint_as_fixed hind hx).trans (D.vec_jointExpect x).symm)

theorem vec_mul_norm_sq (x y : D.algebra) (hy : D.Fixed v y) :
    ‖D.finite.vec (x*y)‖^2 = (⟪(D.expect v (star x*x) : D.W →L[ℂ] D.W) (D.finite.vec y),
      D.finite.vec y⟫_ℂ).re := by
  exact (D.lineSpace v).norm_sq_of_fixed (x := x) (c := D.expect v (star x*x))
    (D.vec_expect v (star x*x)) y (D.fixed_mul hy (D.fixed_star hy))

theorem expect_positive (v : E^2) (x : D.algebra) :
    0 ≤ (D.expect v (star x*x) : D.W →L[ℂ] D.W) :=
  (D.lineSpace v).square_positive (x := x) (c := D.expect v (star x*x)) D.finite_dense
    (D.vec_expect v (star x*x))

end RieszBases.Suspension.Data
