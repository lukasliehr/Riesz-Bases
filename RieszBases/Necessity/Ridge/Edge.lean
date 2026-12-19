module

public import RieszBases.Necessity.Ridge.Layout

@[expose] public section

/-!
# Projections of the two faces and their endpoints

The common source and target projections are the two full rows. Each
one-sided edge omits exactly the corresponding endpoint column.
-/

open Filter Topology Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (D : Data n) (P : Poly n)

namespace Poly

theorem word_row (h : ℝ) : D.Word (D.cut (P.row h)) :=
  word_inter D P.measurable (measurable_height h) (P.word D) (word_height D h)

theorem word_edge (h r : ℝ) : D.Word (D.cut (P.edge h r)) := by
  have he := D.cut_without (P.measurable_row h) (measurable_transverse r)
  exact (congrArg D.Word he).mpr ((P.word_row D h).sub
    (word_inter D (P.measurable_row h) (measurable_transverse r)
      (P.word_row D h) (word_transverse D r)))

theorem endpoint_eq (h r : ℝ) :
    D.endpoint (planePt h r) (P.fiber h r) = D.cut (P.row h ∩ atTransverse r) :=
  (D.endpoint_eq _ (P.measurable_fiber h r)).trans (congrArg D.cut (P.endpoint_set h r))

theorem cut_edge (h r : ℝ) :
    D.cut (P.edge h r) = D.cut (P.row h) - D.endpoint (planePt h r) (P.fiber h r) :=
  (D.cut_without (P.measurable_row h) (measurable_transverse r)).trans
    (congrArg (D.cut (P.row h) - ·) (P.endpoint_eq D h r).symm)

theorem row_endpoint (h r : ℝ) :
    D.cut (P.row h) * D.endpoint (planePt h r) (P.fiber h r) =
      D.endpoint (planePt h r) (P.fiber h r) := by
  rw [P.endpoint_eq D h r]
  exact D.cut_subset ((P.measurable_row h).inter (measurable_transverse r))
    (P.measurable_row h) inter_subset_left

theorem endpoint_disjoint (h : ℝ) {a b : ℝ} (hab : a ≠ b) :
    D.endpoint (planePt h a) (P.fiber h a) * D.endpoint (planePt h b) (P.fiber h b) = 0 := by
  rw [P.endpoint_eq D h a, P.endpoint_eq D h b]
  exact D.cut_disjoint ((P.measurable_row h).inter (measurable_transverse a))
    ((P.measurable_row h).inter (measurable_transverse b))
    (disjoint_left.mpr fun _ h₁ h₂ => hab (h₁.2.symm.trans h₂.2))

theorem line_edge (h r : ℝ) : D.line e0 h * D.cut (P.edge h r) = D.cut (P.edge h r) := by
  refine D.cut_subset (P.measurable_edge h r) (measurableSet_lineSet e0 h) ?_
  intro x hx
  change ⟪(e0 : E^2),lead x⟫ = h
  rw [inner_e0]
  exact hx.1.2

theorem edge_small {M : StarSubalgebra ℂ (D.W →L[ℂ] D.W)}
    (p : Algebra D M) (h a b : ℝ) :
    Cancellation.Small M D.Ω (D.cut (P.edge h a) - D.cut (P.edge h b)) := by
  have hs (r : ℝ) := D.small_endpoint p.corner (planePt h r) (P.measurable_fiber h r)
    (p.column _ (P.measurable_fiber h r))
  rw [P.cut_edge D h a,P.cut_edge D h b,sub_sub_sub_cancel_left]
  exact (hs b).sub (hs a)

theorem edge_mid_disjoint (σ : Bool) (h a r : ℝ) (ha : a = 0 ∨ a = h) :
    Disjoint (P.middle h σ) (P.edge a r) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have h₀ : x 0 = a := hy.1.2
  rcases ha with rfl | rfl <;> linarith [hx.2.1.1,hx.2.1.2]

end Poly

namespace Layout

variable {P} (p : Layout P)

theorem cut_pos (σ : Bool) :
    D.cut (P.limit σ true) =
      D.cut (P.middle p.H σ) + D.cut (P.edge 0 (if σ then p.L else 0)) := by
  have hm := P.measurable_middle p.H σ
  have he := P.measurable_edge 0 (if σ then p.L else 0)
  refine (D.cut_congr_slices (P.limit_measurable σ true) (hm.union he) ?_).trans
    (D.cut_union hm he (P.edge_mid_disjoint _ _ _ _ (Or.inl rfl)))
  exact fun a r => (P.ae_regular a r).mono fun _ hy => p.mem_pos σ hy

theorem cut_neg (σ : Bool) :
    D.cut (P.limit σ false) =
      D.cut (P.middle p.H σ) + D.cut (P.edge p.H (if σ then p.c+p.L else p.c)) := by
  have hm := P.measurable_middle p.H σ
  have he := P.measurable_edge p.H (if σ then p.c+p.L else p.c)
  refine (D.cut_congr_slices (P.limit_measurable σ false) (hm.union he) ?_).trans
    (D.cut_union hm he (P.edge_mid_disjoint _ _ _ _ (Or.inr rfl)))
  exact fun a r => (P.ae_regular a r).mono fun _ hy => p.mem_neg σ hy

theorem input (hgap : ∀ σ τ, ‖D.cut (P.limit σ τ) - D.stationary‖ < 1)
    (σ : Bool) : Input D.stationary (D.cut (P.middle p.H σ))
      (D.cut (P.edge 0 (if σ then p.L else 0)))
      (D.cut (P.edge p.H (if σ then p.c+p.L else p.c))) := by
  have hm := P.measurable_middle p.H σ
  have hs := P.measurable_edge 0 (if σ then p.L else 0)
  have ht := P.measurable_edge p.H (if σ then p.c+p.L else p.c)
  refine ⟨D.stationary_proj,D.isStarProjection_cut hm,D.isStarProjection_cut hs,
    D.isStarProjection_cut ht,D.cut_disjoint hm hs (P.edge_mid_disjoint _ _ _ _ (Or.inl rfl)),
    D.cut_disjoint hm ht (P.edge_mid_disjoint _ _ _ _ (Or.inr rfl)),?_,?_⟩
  · exact (congrArg (fun T => ‖T - D.stationary‖ < 1) (p.cut_pos D σ)).mp (hgap σ true)
  · exact (congrArg (fun T => ‖T - D.stationary‖ < 1) (p.cut_neg D σ)).mp (hgap σ false)

end Layout

end RieszBases.Ridge
