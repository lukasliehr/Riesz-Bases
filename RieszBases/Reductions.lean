module

public import RieszBases.Necessity.StatementB
public import RieszBases.Planar.Polygon

@[expose] public section

/-!
# Necessity in every dimension and the characterization for d ≤ 2

We apply the convex body results to the closure of a convex set of positive
measure. The given set need not be closed or bounded.
-/

open MeasureTheory Set

namespace RieszBases

local notation:max "E^" n:max => EuclideanSpace ℝ (Fin n)

/-- Necessity with the facet clause in every positive dimension. -/
theorem necessity (d : ℕ) (hd : 1 ≤ d) (K : Set (E^d)) (hK : Convex ℝ K)
    (hK₀ : 0 < volume K) (h : AdmitsRieszBasisOfExponentials K) :
    IsPolytope (closure K) ∧ IsCentrallySymmetric (closure K) ∧
      ∀ F, IsFacet (closure K) F → IsCentrallySymmetric F := by
  have hc := isCompact_closure_of_volume_lt_top hK hK₀ (volume_lt_top_of_admits K hK₀ h)
  have hi := interior_closure_nonempty_of_volume_pos hK hK₀
  rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
  · exact rhs_of_isCompact_convex_one hc hK.closure (hi.mono interior_subset)
  · exact statementB d hd2 _ hc hK.closure hi ((admits_congr_ae (ae_eq_closure hK)).mp h)

/-- The first two conclusions of necessity. -/
theorem closure_shape_of_admits (d : ℕ) (hd : 1 ≤ d) (K : Set (E^d)) (hK : Convex ℝ K)
    (hK₀ : 0 < volume K) (h : AdmitsRieszBasisOfExponentials K) :
    IsPolytope (closure K) ∧ IsCentrallySymmetric (closure K) := by
  obtain ⟨hp,hs,_⟩ := necessity d hd K hK hK₀ h
  exact ⟨hp,hs⟩

/-- The full characterization for dimensions one and two. -/
theorem mainResult_le_two (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 2) (K : Set (E^d))
    (hK : Convex ℝ K) (hK₀ : 0 < volume K) :
    AdmitsRieszBasisOfExponentials K ↔
      IsPolytope (closure K) ∧ IsCentrallySymmetric (closure K) ∧
        ∀ F, IsFacet (closure K) F → IsCentrallySymmetric F := by
  refine ⟨necessity d hd K hK hK₀,?_⟩
  · rintro ⟨hp, hs, _⟩
    rw [admits_congr_ae (ae_eq_closure hK)]
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · exact admits_of_isCompact_convex_one hp.isCompact hK.closure
        (hK₀.trans_le (measure_mono subset_closure))
    · exact sufficiency_dim_two _ hp (interior_closure_nonempty_of_volume_pos hK hK₀) hs

end RieszBases
