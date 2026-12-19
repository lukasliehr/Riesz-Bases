module

public import RieszBases.Necessity.Cutoff.CornerWords
public import RieszBases.Necessity.Cutoff.Ball
public import RieszBases.Necessity.Suspension.TailFlow

@[expose] public section

/-!
# Compatibility of all the spectral directions in the suspension
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Suspension.Data

open Cutoff

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)
variable {n : ℕ} (D : Data n)

theorem scalar_flow_add (v w : E^(n+2)) (s : ℝ) :
    (D.scalar (v+w)).flow s = (D.scalar v).flow s * (D.scalar w).flow s := by
  simp only [D.scalar_flow, smul_add, flow_add, map_mul]

def pureTail (w : E^(n+2)) : E^(n+2) := w - pack (lead w) (0 : Tail n)

theorem lead_pureTail (w : E^(n+2)) : lead (pureTail w) = 0 := by
  ext i
  fin_cases i <;> simp [lead, pureTail, pack, consE]

theorem flow_decomp (w : E^(n+2)) (s : ℝ) :
    (D.scalar w).flow s =
      (D.scalar (pureTail w)).flow s * D.twist (s • lead w) 0 := by
  exact (congrArg (fun z : E^(n+2) => (D.scalar z).flow s)
    (sub_add_cancel w (pack (lead w) 0)).symm).trans
    ((D.scalar_flow_add _ _ _).trans (congrArg
      (fun U => (D.scalar (pureTail w)).flow s * U) (D.scalar_pack (lead w) s)))

theorem scalar_isometry (w : E^(n+2)) (s : ℝ) :
    star ((D.scalar w).flow s) * (D.scalar w).flow s = 1 := by
  let T := (D.scalar w).flow s
  let V : D.W →ₗᵢ[ℂ] D.W := ⟨T.toLinearMap, (D.scalar w).flow_norm s⟩
  ext1 x
  refine ext_inner_left ℂ fun y => ?_
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self]
  exact V.inner_map_map _ _


theorem tail_mem (w : E^(n+2)) (s : ℝ) :
    (D.scalar (pureTail w)).flow s ∈ D.algebra := by
  refine D.mem_algebra.mpr fun X hX => ?_
  exact (D.commute_tail_flow (fun m => D.right_comm (D.elem_mem hX) (D.elem_mem (.tail m)))
    (lead_pureTail w) s).eq

def motionOp (w : E^(n+2)) (s : ℝ) : D.algebra →ₗ[ℂ] D.algebra :=
  (LinearMap.mul ℂ D.algebra ⟨_, D.tail_mem w s⟩).comp
    (D.action (s • lead w)).toAlgEquiv.toLinearEquiv.toLinearMap

theorem motion_vec (w : E^(n+2)) (s : ℝ) (x : D.algebra) :
    D.finite.vec (D.motionOp w s x) = (D.scalar w).flow s (D.finite.vec x) := by
  exact (congrArg ((D.scalar (pureTail w)).flow s) (D.vec_action (s • lead w) x)).trans
    (congrArg (fun U : D.W →L[ℂ] D.W => U (D.finite.vec x)) (D.flow_decomp w s).symm)

private theorem isoProduct {R : Type*} [Ring R] [StarRing R] {T : R}
    (ht : star T * T = 1) (x y : R) : star (T * x) * (T * y) = star x * y := by
  rw [star_mul, ← mul_assoc, mul_assoc (star x) (star T) T, ht, mul_one]

set_option maxHeartbeats 850000

theorem motion_prod (w : E^(n+2)) (s : ℝ) (x y : D.algebra) :
    star (D.motionOp w s x) * D.motionOp w s y = D.action (s • lead w) (star x * y) := by
  let T : D.algebra := ⟨_, D.tail_mem w s⟩
  have he : star T * T = 1 := Subtype.ext (D.scalar_isometry (pureTail w) s)
  let α := D.action (s • lead w)
  change star (T * α x) * (T * α y) = α (star x * y)
  exact (isoProduct (R := D.algebra) (T := T) he (α x) (α y)).trans ((congrArg (· * α y) (α.map_star' x).symm).trans
    (α.map_mul' (star x) y).symm)

theorem test_motion (v : E^2) (w : E^(n+2)) (s : ℝ) (f x : D.algebra) :
    (D.lineSpace v).test (D.motionOp w s f) (D.finite.vec (D.motionOp w s x)) =
    D.twist (s • lead w) 0 ((D.lineSpace v).test f (D.finite.vec x)) := by
  have he := (congrArg D.finite.vec (D.motion_prod w s f x)).trans
    (D.vec_action _ (star f * x))
  exact (congrArg (D.fixed v) he).trans (congrArg
    (fun T : D.W →L[ℂ] D.W => T (D.finite.vec (star f * x)))
    (D.twist_commute_fixed (s • lead w) 0 v).eq.symm)

set_option maxHeartbeats 750000 in
def motion (v : E^2) (w : E^(n+2)) :
    (D.lineSpace v).Motion (D.scalar w) where
  T := D.motionOp w
  diag := by
    intro s x
    exact (congrArg (fun y => (D.scalar w).Acts (D.finite.vec x) y (fun b => Cutoff.phase (s*b)))
      (D.motion_vec w s x)).mpr ((D.scalar w).flow_acts _ _)
  dense := D.finite_dense
  faithful := D.finite_faithful
  preserve := by
    intro s f x g y
    refine (congrArg₂ (inner ℂ) (D.test_motion v w s f x) (D.test_motion v w s g y)).trans ?_
    exact (D.translate (s • lead w)).inner_map_map _ _


theorem twist_preserves (v u : E^2) :
    (D.lineSpace v).relative.Preserves (D.twist u 0) := by
  simpa only [D.scalar_pack, one_smul] using (D.motion v (pack u 0)).compatible.flow 1

private theorem mul_ball {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : TraceSpace H} (B : F.Line) (a : F.A) (ha : ‖a‖ ≤ 1) {M : ℝ} {x : H}
    (h : x ∈ ball B.pairing F.vec M) : (a : H →L[ℂ] H) x ∈ ball B.pairing F.vec M := by
  refine map_mem_closure (a : H →L[ℂ] H).continuous h ?_
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨a * y,?_,rfl⟩
  exact (B.gauge_mul a y).trans ((mul_le_of_le_one_left (gauge_nonneg _ _) ha).trans hy)

theorem mask_ball (v : E^2) (t : T^2) (k : Index) {x : D.W} {M : ℝ}
    (h : x ∈ ball (D.lineSpace v).pairing D.finite.vec M) :
    D.mask t k (D.twist (step t k) 0 x) ∈ ball (D.lineSpace v).pairing D.finite.vec M := by
  have he := (D.motion v (pack (step t k) 0)).orbit.flow_ball 1 h
  have h₀ : (D.scalar (pack (step t k) 0)).flow 1 = D.twist (step t k) 0 :=
    (D.scalar_pack _ _).trans (congrArg (fun z => D.twist z 0) (one_smul ℝ _))
  exact mul_ball (D.lineSpace v) ⟨_,D.mask_mem t k⟩ (D.mask_norm t k)
    ((congrArg (fun U : D.W →L[ℂ] D.W =>
      U x ∈ ball (D.lineSpace v).pairing D.finite.vec M) h₀).mp he)

section Average

variable {H X K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (R : Relative H X K)

omit [CompleteSpace H] in
private theorem sum_preserves {I : Type*} (s : Finset I) (f : I → H →L[ℂ] H)
    (h : ∀ i, R.Preserves (f i)) : R.Preserves (∑ i ∈ s, f i) := by
  intro x hx
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨⟨0,fun _ => ball_zero le_rfl⟩,fun L hL => by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i x hx).add ih

private theorem avg_preserves {I : Type*} (s : Finset I) (f : (T^2) → I → H →L[ℂ] H)
    (T : H →L[ℂ] H)
    (hi : ∀ x, Integrable (fun t => (∑ i ∈ s, f t i) x) volume)
    (he : ∀ x, T x = ∫ t, (∑ i ∈ s, f t i) x)
    (hb : ∀ t i M x, x ∈ ball R.p R.ι M → f t i x ∈ ball R.p R.ι M)
    (hv : ∀ t, R.Preserves (∑ i ∈ s, f t i)) : R.Preserves T := by
  intro x hx
  obtain ⟨M,hM⟩ := hx.1
  simp_rw [he]
  refine Relative.null_integral (M := s.card * M)
    (f := fun t n => (∑ i ∈ s, f t i) (x n)) (fun _ => hi _) ?_
    (fun t => hv t _ hx)
  intro t n
  rw [sum_apply]
  exact ball_sum s _ (fun k _ => hb t k _ _ (hM n))

end Average

theorem maskedShift_preserves (v : E^2) (t : T^2) :
    (D.lineSpace v).relative.Preserves (D.maskedShift t) :=
  sum_preserves (D.lineSpace v).relative offsets (fun k => D.mask t k * D.twist (step t k) 0)
    (fun k => ((D.lineSpace v).left_preserves ⟨_,D.mask_mem t k⟩).mul
      (D.twist_preserves v (step t k)))

theorem stationary_preserves (v : E^2) :
    (D.lineSpace v).relative.Preserves D.stationary :=
  avg_preserves (D.lineSpace v).relative offsets
    (fun t k => D.mask t k * D.twist (step t k) 0)
    D.stationary D.integrable_maskedShift D.stationary_apply
    (fun t k _ _ => D.mask_ball v t k) (D.maskedShift_preserves v)

theorem word_preserves (v : E^2) {T : D.W →L[ℂ] D.W} (h : D.Word T) :
    (D.lineSpace v).relative.Preserves T := by
  have (w : E^(n+2)) (j : Block) : SFinite ((D.scalar w).μ j) := by
    change SFinite (D.R.modelMeasure j.1); infer_instance
  induction h with
  | one => exact Relative.Preserves.one
  | left g hm hb => exact (D.lineSpace v).left_preserves ⟨_, D.elem_mem (.coeff g hm hb)⟩
  | stationary => exact D.stationary_preserves v
  | ico w a b h => exact (D.motion v w).compatible.Ico h
  | icc w a b h => exact (D.motion v w).compatible.Icc h
  | ioc w a b h => exact (D.motion v w).compatible.Ioc h
  | ioo w a b h => exact (D.motion v w).compatible.Ioo h
  | singleton w a => exact (D.motion v w).compatible.singleton a
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂
  | smul c _ h => exact h.smul c

end RieszBases.Suspension.Data
