module

public import RieszBases.Necessity.Suspension.ProductBound
public import RieszBases.Necessity.Suspension.Factor

@[expose] public section

/-!
# Finite operator words

We include only bounded interval cuts. The geometric construction uses
intersections with a fixed box before passing to the exchange operators.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (D : Data n)

inductive Word : (D.W →L[ℂ] D.W) → Prop where
  | one : Word 1
  | left (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) :
      Word (D.left g hm hb)
  | stationary : Word D.stationary
  | ico (w : E^(n+2)) (a b : ℝ) (h : a ≤ b) :
      Word ((D.scalar w).proj (show MeasurableSet (Ico a b) from measurableSet_Ico))
  | icc (w : E^(n+2)) (a b : ℝ) (h : a ≤ b) :
      Word ((D.scalar w).proj (show MeasurableSet (Icc a b) from measurableSet_Icc))
  | ioc (w : E^(n+2)) (a b : ℝ) (h : a ≤ b) :
      Word ((D.scalar w).proj (show MeasurableSet (Ioc a b) from measurableSet_Ioc))
  | ioo (w : E^(n+2)) (a b : ℝ) (h : a < b) :
      Word ((D.scalar w).proj (show MeasurableSet (Ioo a b) from measurableSet_Ioo))
  | singleton (w : E^(n+2)) (a : ℝ) :
      Word ((D.scalar w).proj (measurableSet_singleton a))
  | add {A B} (hA : Word A) (hB : Word B) : Word (A+B)
  | mul {A B} (hA : Word A) (hB : Word B) : Word (A*B)
  | smul (c : ℂ) {A} (hA : Word A) : Word (c • A)

theorem star_scalar_proj (w : E^(n+2)) {B : Set ℝ} (hB : MeasurableSet B) :
    star ((D.scalar w).proj hB) = (D.scalar w).proj hB := by
  have hm : MeasurableSet {y | ⟪w,y⟫_ℝ ∈ B} :=
    (measurable_const.inner measurable_id) hB
  have h : IsStarProjection ((D.scalar w).proj hB) :=
    (congrArg IsStarProjection (D.scalar_proj w hB)).mpr (D.isStarProjection_cut hm)
  exact h.isSelfAdjoint.star_eq

namespace Word

variable {D} {A B : D.W →L[ℂ] D.W}

theorem adj (h : D.Word A) : D.Word (star A) := by
  induction h with
  | one => rw [star_one]; exact .one
  | left g hm hb => rw [D.star_left g hm hb]; exact .left _ _ _
  | stationary => rw [D.stationary_proj.isSelfAdjoint.star_eq]; exact .stationary
  | ico w a b h => rw [D.star_scalar_proj]; exact .ico w a b h
  | icc w a b h => rw [D.star_scalar_proj]; exact .icc w a b h
  | ioc w a b h => rw [D.star_scalar_proj]; exact .ioc w a b h
  | ioo w a b h => rw [D.star_scalar_proj]; exact .ioo w a b h
  | singleton w a => rw [D.star_scalar_proj]; exact .singleton w a
  | @add X Y _ _ h₁ h₂ => exact (congrArg D.Word (star_add X Y)).mpr (.add h₁ h₂)
  | mul _ _ h₁ h₂ => rw [star_mul]; exact .mul h₂ h₁
  | smul c _ ih => rw [star_smul]; exact .smul _ ih

theorem zero : D.Word 0 := by
  exact (congrArg D.Word (zero_smul ℂ (1 : D.W →L[ℂ] D.W))).mp (.smul 0 .one)

theorem neg (h : D.Word A) : D.Word (-A) :=
  (congrArg D.Word (neg_one_smul ℂ A)).mp (h.smul (-1))

theorem sub (h : D.Word A) (h' : D.Word B) : D.Word (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem sum {ι : Type*} (s : Finset ι) (f : ι → D.W →L[ℂ] D.W)
    (h : ∀ i ∈ s, D.Word (f i)) : D.Word (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Word

end RieszBases.Suspension.Data
