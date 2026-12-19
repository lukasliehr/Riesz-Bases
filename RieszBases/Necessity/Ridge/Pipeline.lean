module

public import RieszBases.Necessity.Ridge.Edge

@[expose] public section

/-!
# From a normalized layout to the four columns

This file combines the four limit projections with the paired polar
construction. It keeps the transverse cutoff theorem separate from the
geometric section computations.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {D : Data n} {P : Poly n} {M : StarSubalgebra ℂ (D.W →L[ℂ] D.W)}

namespace Layout

variable (p : Layout P)

def ends : Ends n where
  z := planePt 0 p.L
  w := planePt p.H p.c
  F₁ := P.fiber 0 0
  F₂ := P.fiber 0 p.L
  F₃ := P.fiber p.H p.c
  F₄ := P.fiber p.H (p.c+p.L)
  m₁ := P.measurable_fiber _ _
  m₂ := P.measurable_fiber _ _
  m₃ := P.measurable_fiber _ _
  m₄ := P.measurable_fiber _ _
  c₁ := P.fiber_small _ _
  c₂ := P.fiber_small _ _
  c₃ := P.fiber_small _ _
  c₄ := P.fiber_small _ _

theorem ends_add : p.ends.z + p.ends.w = planePt p.H (p.c+p.L) := by
  change planePt 0 p.L + planePt p.H p.c = _
  rw [planePt_add,zero_add,add_comm p.L]

set_option maxHeartbeats 800000 in
theorem exchanges_exist (a : Transverse D M)
    (hgap : ∀ σ τ, ‖D.cut (P.limit σ τ) - D.stationary‖ < 1) :
    Nonempty (Exchanges D M p.ends) := by
  have he := P.word_edge D 0 p.L
  have hp := a.good_middle (a.mem (show D.cut (P.edge 0 p.L) ∈ words D from he))
    (P.line_edge D 0 p.L) P p.hH
  obtain ⟨U,V,hU,hV,hs,hUs,hUt,hVs,hVt⟩ :=
    exchanges a.closed a.mem (p.input D hgap true) (p.input D hgap false)
      hp.first he (P.word_edge D p.H (p.c+p.L)) Data.Word.stationary
      hp.second (P.word_edge D 0 0) (P.word_edge D p.H p.c)
      hp.diff (P.edge_small D a.toAlgebra 0 p.L 0) (P.edge_small D a.toAlgebra p.H (p.c+p.L) p.c)
  refine ⟨⟨D.cut (P.row 0),D.cut (P.row p.H),U,V,
    D.isStarProjection_cut (P.measurable_row _),D.isStarProjection_cut (P.measurable_row _),
    hU,hV,?_,?_,?_,?_,?_,?_,?_,?_,?_,hs⟩⟩
  · exact hUs.trans (P.cut_edge D 0 p.L)
  · have h := hVs.trans (P.cut_edge D 0 0)
    rw [planePt_zero] at h
    exact h
  · exact hUt.trans ((P.cut_edge D p.H (p.c+p.L)).trans
      (congrArg (fun z => D.cut (P.row p.H) - D.endpoint z p.ends.F₄) p.ends_add.symm))
  · exact hVt.trans (P.cut_edge D p.H p.c)
  · have h := P.row_endpoint D 0 0
    rw [planePt_zero] at h
    exact h
  · exact P.row_endpoint D 0 p.L
  · exact P.row_endpoint D p.H p.c
  · exact Eq.mpr (congrArg (fun z => D.cut (P.row p.H) * D.endpoint z p.ends.F₄ =
      D.endpoint z p.ends.F₄) p.ends_add) (P.row_endpoint D p.H (p.c+p.L))
  · exact Eq.mpr (congrArg (fun z => D.endpoint z p.ends.F₄ *
      D.endpoint p.ends.w p.ends.F₃ = 0) p.ends_add)
      (P.endpoint_disjoint D p.H (show p.c+p.L ≠ p.c by linarith [p.hL]))

theorem ridge_of_layout {S : Set (E^(n+1))} {u : E^(n+1)}
    (a : Transverse D M) (hgap : ∀ σ τ, ‖D.cut (P.limit σ τ) - D.stationary‖ < 1)
    (v : Volumes p.ends S u) : Nonempty (RidgeData S u) := by
  obtain ⟨q⟩ := p.exchanges_exist a hgap
  exact ⟨assemble a.toAlgebra q v⟩

end Layout

end RieszBases.Ridge
