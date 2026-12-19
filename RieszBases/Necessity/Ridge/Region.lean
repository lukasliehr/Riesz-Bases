module

public import RieszBases.Necessity.Suspension.Columns
public import RieszBases.Necessity.Suspension.ProductBound

@[expose] public section

/-!
# Set operations in the joint calculus

Tail-null errors can be removed separately at every leading coordinate.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (D : Data n) {A B Z : Set (E^(n+2))}

theorem cut_empty : D.cut ∅ = 0 := by
  refine D.cut_null .empty fun a r => ?_
  simp

theorem cut_disjoint (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : Disjoint A B) :
    D.cut A * D.cut B = 0 :=
  (D.cut_mul ha hb).trans ((congrArg D.cut hd.inter_eq).trans D.cut_empty)

theorem cut_subset (ha : MeasurableSet A) (hb : MeasurableSet B) (h : A ⊆ B) :
    D.cut B * D.cut A = D.cut A :=
  (D.cut_mul hb ha).trans (congrArg D.cut (inter_eq_right.mpr h))

theorem cut_subset' (ha : MeasurableSet A) (hb : MeasurableSet B) (h : A ⊆ B) :
    D.cut A * D.cut B = D.cut A :=
  (D.cut_mul ha hb).trans (congrArg D.cut (inter_eq_left.mpr h))

private theorem spec_union {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (R : UnitaryRepZd (n+2) H) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hd : Disjoint A B) : spec R (A ∪ B) = spec R A + spec R B := by
  refine eq_on_modes R fun k x => ?_
  rw [add_apply, spec_mode,spec_mode,spec_mode,preimage_union,
    R.spec_union (measurable_freq k ha) (measurable_freq k hb) (hd.preimage _),add_apply,map_add]

theorem cut_union (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : Disjoint A B) :
    D.cut (A ∪ B) = D.cut A + D.cut B := by
  exact (congrArg D.U.conjStarAlgEquiv (spec_union D.R ha hb hd)).trans
    (by
      refine ContinuousLinearMap.ext fun x => ?_
      exact map_add D.U (spec D.R A (D.U.symm x)) (spec D.R B (D.U.symm x)))

theorem cut_without (ha : MeasurableSet A) (hb : MeasurableSet B) :
    D.cut (A \ B) = D.cut A - D.cut (A ∩ B) := by
  have he := D.cut_union (ha.diff hb) (ha.inter hb)
    (disjoint_left.mpr fun _ h h' => h.2 h'.2)
  rw [sdiff_union_inter] at he
  exact eq_sub_iff_add_eq.mpr he.symm

theorem cut_sub (ha : MeasurableSet A) (hb : MeasurableSet B) (h : B ⊆ A) :
    D.cut (A \ B) = D.cut A - D.cut B := by
  rw [D.cut_without ha hb, inter_eq_right.mpr h]

theorem cut_congr_slices (ha : MeasurableSet A) (hb : MeasurableSet B)
    (he : ∀ a r : ℝ, ∀ᵐ y : E^n, consE a (consE r y) ∈ A ↔ consE a (consE r y) ∈ B) :
    D.cut A = D.cut B := by
  have hz : D.cut (A \ B) = 0 := by
    refine D.cut_null (ha.diff hb) fun a r => ?_
    have h : ∀ᵐ y, consE a (consE r y) ∉ A \ B := by
      filter_upwards [he a r] with y hy h
      exact h.2 (hy.mp h.1)
    simpa only [ae_iff,not_not] using h
  have hz' : D.cut (B \ A) = 0 := by
    refine D.cut_null (hb.diff ha) fun a r => ?_
    have h : ∀ᵐ y, consE a (consE r y) ∉ B \ A := by
      filter_upwards [he a r] with y hy h
      exact h.2 (hy.mpr h.1)
    simpa only [ae_iff,not_not] using h
  rw [D.cut_without ha hb, sub_eq_zero] at hz
  rw [D.cut_without hb ha, inter_comm, sub_eq_zero] at hz'
  exact hz.trans hz'.symm

theorem cut_null_error (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hnull : ∀ a r : ℝ, volume {y | consE a (consE r y) ∈ Z} = 0)
    (he : ∀ x, x ∉ Z → (x ∈ A ↔ x ∈ B)) :
    D.cut A = D.cut B := by
  refine D.cut_congr_slices ha hb fun a r => ?_
  have h : ∀ᵐ y, consE a (consE r y) ∉ Z := by
    simpa only [ae_iff,not_not] using hnull a r
  exact h.mono fun _ hy => he _ hy

theorem bound_small (ha : Small A)
    (h : ‖D.proj A - D.M‖ ≤ gap D.γ) : ‖D.cut A - D.stationary‖ ≤ gap D.γ := by
  refine (D.norm_cut_sub_stationary A).le.trans ?_
  have he : spec D.R A = D.proj A := spec_small (H := D.H) (n := n) (B := A) D.R ha
  exact Eq.mpr (congrArg (fun T : D.G →L[ℂ] D.G => ‖T-D.M‖ ≤ gap D.γ) he) h

end RieszBases.Suspension.Data
