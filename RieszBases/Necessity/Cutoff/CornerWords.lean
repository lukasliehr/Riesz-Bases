module

public import RieszBases.Necessity.Cutoff.Corner
public import RieszBases.Necessity.Suspension.Commute
public import RieszBases.Necessity.Suspension.Word

@[expose] public section

/-!
# The operator words belong to the commutant of the joint right action
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)
variable {n : ℕ} (D : Data n)

private theorem commute_of_conj {A : Type*} [Monoid A] {u v x : A} (h : u*x*v = x)
    (hi : v*u = 1) : Commute x u := by
  have hh := congrArg (fun t => t * u) h
  rw [mul_assoc, hi, mul_one] at hh
  exact hh.symm

theorem right_commute_translate (v : E^2) {x : D.algebra} (h : D.action v x = x) :
    Commute (D.right x) (D.twist v 0) := by
  have hx : D.autom v (x : D.W →L[ℂ] D.W) = (x : D.W →L[ℂ] D.W) := congrArg Subtype.val h
  have he := (D.autom_right v (x : D.W →L[ℂ] D.W)).trans (congrArg D.right hx)
  exact commute_of_conj (x := D.right x) (u := D.twist v 0) (v := D.twist (-v) 0)
    he (D.neg_shift v)

theorem right_commute_twist {x : D.algebra} (h : D.Joint x) (v : E^2) (m : Tail n) :
    Commute (D.right x) (D.twist v m) := by
  have h₁ := D.right_commute_translate v ((D.joint_iff_action x).mp h v)
  have h₂ : Commute (D.right x) (D.twist 0 m) :=
    D.right_comm x.property (D.elem_mem (.tail m))
  simpa only [D.twist_mul, add_zero, zero_add] using h₁.mul_right h₂

theorem twist_mem_cornerAlgebra (v : E^2) (m : Tail n) : D.twist v m ∈ D.cornerAlgebra :=
  D.mem_cornerAlgebra.mpr fun _ h => (D.right_commute_twist h v m).eq

theorem cut_mem_cornerAlgebra {B : Set (E^(n+2))} (hB : MeasurableSet B) :
    D.cut B ∈ D.cornerAlgebra :=
  D.mem_cornerAlgebra.mpr fun _ h => (D.commute_cut (D.right_commute_twist h) hB).eq

theorem mask_eq_left (t : T^2) (k : Index) :
    D.mask t k = D.left ((D.patch t k).indicator 1)
      (measurable_one.indicator (D.measurableSet_patch t k)) (norm_indicator_one_le _) := by
  ext x i : 3
  rw [mask_apply, indL2_of_measurableSet (D.measurableSet_patch t k)]
  rfl

theorem mask_mem (t : T^2) (k : Index) : D.mask t k ∈ D.algebra := by
  rw [mask_eq_left]
  exact D.elem_mem (.coeff _ _ _)

theorem mask_norm (t : T^2) (k : Index) : ‖D.mask t k‖ ≤ 1 := by
  rw [mask_eq_left]
  exact D.norm_left_le _ _ _

theorem maskedShift_mem_cornerAlgebra (t : T^2) : D.maskedShift t ∈ D.cornerAlgebra :=
  D.cornerAlgebra.sum_mem fun k _ => mul_mem (D.algebra_le_cornerAlgebra (D.mask_mem t k))
    (D.twist_mem_cornerAlgebra _ _)

theorem stationary_mem_cornerAlgebra : D.stationary ∈ D.cornerAlgebra :=
  D.mem_cornerAlgebra.mpr fun x h =>
    (D.stationary_commute (fun t => D.mem_cornerAlgebra.mp
      (D.maskedShift_mem_cornerAlgebra t) x h)).eq

theorem isClosed_cornerAlgebra : IsClosed (D.cornerAlgebra : Set (D.W →L[ℂ] D.W)) := by
  refine closure_subset_iff_isClosed.mp fun T h => D.mem_cornerAlgebra.mpr fun x hx => ?_
  have hc : IsClosed {U : D.W →L[ℂ] D.W | D.right x * U = U * D.right x} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  exact hc.closure_subset_iff.mpr (fun U hU => D.mem_cornerAlgebra.mp hU x hx) h

theorem scalar_mem_cornerAlgebra (v : E^(n+2)) {S : Set ℝ} (h : MeasurableSet S) :
    (D.scalar v).proj h ∈ D.cornerAlgebra :=
  (D.scalar_proj v h).symm ▸ D.cut_mem_cornerAlgebra ((measurable_const.inner measurable_id) h)

theorem word_mem_cornerAlgebra {T : D.W →L[ℂ] D.W} (h : D.Word T) :
    T ∈ D.cornerAlgebra := by
  induction h with
  | one => exact one_mem _
  | left g hm hb => exact D.left_mem_cornerAlgebra g hm hb
  | stationary => exact D.stationary_mem_cornerAlgebra
  | ico w a b h => exact D.scalar_mem_cornerAlgebra _ _
  | icc w a b h => exact D.scalar_mem_cornerAlgebra _ _
  | ioc w a b h => exact D.scalar_mem_cornerAlgebra _ _
  | ioo w a b h => exact D.scalar_mem_cornerAlgebra _ _
  | singleton w a => exact D.scalar_mem_cornerAlgebra _ _
  | add _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul _ _ h₁ h₂ => exact mul_mem h₁ h₂
  | smul c _ h => exact D.cornerAlgebra.smul_mem h c

end RieszBases.Suspension.Data
