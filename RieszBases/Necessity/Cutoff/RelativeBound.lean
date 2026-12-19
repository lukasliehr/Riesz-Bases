module

public import RieszBases.Necessity.Cutoff.Fixed
public import RieszBases.Necessity.Cutoff.BoundCore

@[expose] public section

/-!
# The relative ball estimate for transverse row columns

A bounded approximation in the second fixed algebra can be cut down
using continuous functional calculus of its expected square. The
discarded part has Hilbert norm at most twice the approximation error.
This avoids any coefficient summability condition on the original vector.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

noncomputable section

namespace RieszBases.Suspension.Data

open Cutoff

local notation "E^" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (D : Data n) {v w : E^2}

theorem trim_mem (x : D.algebra) : trim (x : D.W →L[ℂ] D.W) ∈ D.algebra := by
  refine D.mem_algebra.mpr fun Y hY => ?_
  have h : Commute (D.right Y) (x : D.W →L[ℂ] D.W) := D.mem_algebra.mp x.property Y hY
  exact (trim_comm h.symm).symm.eq

def dropped (x : D.algebra) : D.algebra := ⟨_, D.trim_mem x⟩

theorem dropped_joint {x : D.algebra} (hx : D.Joint x) : D.Joint (D.dropped x) := by
  refine (D.joint_iff_action _).mpr fun t => (D.commute_action_iff _ _).mp ?_
  have h := (D.commute_action_iff t _).mpr ((D.joint_iff_action _).mp hx t)
  exact (trim_comm h.symm).symm

theorem dropped_norm (x : D.algebra) : ‖D.dropped x‖ ≤ 1 :=
  trim_norm (x : D.W →L[ℂ] D.W)

theorem fixed_sub {x y : D.algebra} (hx : D.Fixed v x) (hy : D.Fixed v y) :
    D.Fixed v (x-y) := by
  refine (D.fixed_iff_action _ _).mpr fun t => ?_
  exact (map_sub (D.action (t • v)) x y).trans (congrArg₂ (· - ·)
    ((D.fixed_iff_action _ x).mp hx t) ((D.fixed_iff_action _ y).mp hy t))

theorem fixed_one (v : E^2) : D.Fixed v 1 := D.fixed_Ω v

theorem right_norm_le {x : D.algebra} (hx : ‖x‖ ≤ 1) (z : D.W) :
    ‖D.right x z‖ ≤ ‖z‖ := by
  rw [right_apply, norm_reflect]
  refine ((star (x : D.W →L[ℂ] D.W)).le_opNorm _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) ((star_op_norm (x : D.W →L[ℂ] D.W)).le.trans
    hx)).trans (D.norm_reflect z).le

def RightBound (z : D.W) : Prop :=
  ∀ c : D.algebra, D.Joint c → ‖D.right c z‖ ≤ ‖D.finite.vec c‖

theorem relative_approx (hind : ∀ z, ⟪v,z⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 → z = 0)
    {z : D.W} (hb : D.RightBound z) {x : D.algebra} (hx : D.Fixed w x) :
    ∃ y : D.algebra, ‖D.expect v (star y*y)‖ ≤ 5 ∧
      ‖D.finite.vec y - z‖ ≤ 3 * ‖D.finite.vec x - z‖ := by
  let c := D.expect v (star x*x)
  have hc : D.Joint c := by
    have he := D.expect_joint hind (D.fixed_mul (D.fixed_star hx) hx)
    exact (congrArg D.Joint he).mpr (D.jointExpect_fixed _)
  let r := D.dropped c
  have hr : D.Joint r := D.dropped_joint hc
  have hu : D.Fixed v r := D.fixed_of_joint hr
  have hd : D.Fixed v (1-r) := D.fixed_sub (D.fixed_one v) hu
  have hpos : 0 ≤ (c : D.W →L[ℂ] D.W) := D.expect_positive v x
  refine ⟨x * (1-r), ?_, ?_⟩
  · exact TraceSpace.Line.clip_estimate (F := D.finite) x c r (D.expect v)
      hpos rfl rfl (D.expect_mul_left hd) (D.expect_mul_right hd)
  · exact TraceSpace.Line.clip_distance (F := D.finite) x c r z (D.right r)
      hpos rfl (D.vec_mul_norm_sq x r hu) (hb r hr) (D.right_vec x r)
      (D.right_norm_le (D.dropped_norm c))

theorem fixed_dense {x : D.W} (hx : D.fixed v x = x) :
    x ∈ closure (D.finite.vec '' {b | D.Fixed v b}) := by
  rw [← hx]
  refine map_mem_closure (D.fixed v).continuous (D.finite_dense x) ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨D.expect v y, D.expect_fixed v y, D.vec_expect v y⟩

theorem approx_exists (hind : ∀ z, ⟪v,z⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 → z = 0)
    {z : D.W} (hz : D.fixed w z = z) (hb : D.RightBound z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : D.algebra, ‖D.expect v (star y*y)‖ ≤ 5 ∧ ‖D.finite.vec y - z‖ < ε := by
  refine (Metric.mem_closure_iff.mp (D.fixed_dense hz) (ε/3) (by linarith)).elim fun u hu => ?_
  refine hu.1.elim fun x hx => ?_
  have he : ‖D.finite.vec x - z‖ < ε/3 := by
    rw [← dist_eq_norm, dist_comm, hx.2]
    exact hu.2
  exact (D.relative_approx hind hb (x := x) hx.1).elim fun y hy =>
    ⟨y, hy.1, hy.2.trans_lt (by linarith)⟩

theorem transverse_ball (hind : ∀ z, ⟪v,z⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 → z = 0)
    {z : D.W} (hz : D.fixed w z = z) (hb : D.RightBound z) :
    z ∈ ball (D.lineSpace v).pairing D.finite.vec 3 :=
  (D.lineSpace v).closure_bound (D.expect v) (D.vec_expect v) (D.approx_exists hind hz hb)

theorem transverse_right (hind : ∀ z, ⟪v,z⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 → z = 0)
    {z : D.W} (hz : D.fixed w z = z) (hb : D.RightBound z)
    {b : D.algebra} (hb' : D.Fixed v b) :
    ‖D.right b z‖ ≤ 3 * ‖D.finite.vec b‖ :=
  TraceSpace.Line.closure_right (F := D.finite) (D.expect v) (D.approx_exists hind hz hb)
    b (D.right b) (fun y => D.right_vec y b) (fun y => D.vec_mul_norm_sq y b hb')

end RieszBases.Suspension.Data
