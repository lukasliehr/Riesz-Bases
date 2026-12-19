module

public import RieszBases.Necessity.Ridge.Complete
public import RieszBases.Necessity.Shape

@[expose] public section

namespace RieszBases

/-- **Proposition 11.3** (paper, Sections 10–11). Let `d ≥ 3` and let `K ⊆ ℝ^d` be a centrally
symmetric polytope with nonempty interior that admits a Riesz basis of exponentials. Then every
facet of `K` is centrally symmetric. -/
theorem prop_facets (d : ℕ) (hd : 3 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hP : IsPolytope K) (hint : (interior K).Nonempty) (hsym : IsCentrallySymmetric K)
    (h : AdmitsRieszBasisOfExponentials K) :
    ∀ F, IsFacet K F → IsCentrallySymmetric F := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hn : 1 ≤ n := by omega
  exact facets_of_ridge_data hn hP hint hsym h Ridge.exists_ridge_data

/-- **Statement (B)** (paper, Sections 7–11). Let `d ≥ 2` and let `K ⊆ ℝ^d` be a convex body that
admits a Riesz basis of exponentials. Then `K` is a centrally symmetric polytope whose facets are
centrally symmetric. -/
theorem statementB (d : ℕ) (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hKc : IsCompact K) (hKcv : Convex ℝ K) (hint : (interior K).Nonempty)
    (h : AdmitsRieszBasisOfExponentials K) :
    IsPolytope K ∧ IsCentrallySymmetric K ∧ ∀ F, IsFacet K F → IsCentrallySymmetric F := by
  obtain ⟨hP, hsym⟩ := necessary_shape d hd K hKc hKcv hint h
  refine ⟨hP, hsym, ?_⟩
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | hd3
  · exact fun F hF => isCentrallySymmetric_of_isFacet_two hKc hKcv hF
  · exact prop_facets d hd3 K hP hint hsym h

end RieszBases
