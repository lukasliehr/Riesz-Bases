module

public import RieszBases.OneDim
public import RieszBases.Sufficiency.StatementA
public import RieszBases.Reductions

@[expose] public section

/-!
# Theorem 1.1 from statements (A), (B) and the planar case

This file carries out the reductions of Section 2 of the paper:

* if `K` admits a Riesz basis of exponentials, then `volume K < ∞`, so `K` is bounded and
  `closure K` is a convex body; since `K =ᵐ closure K`, also `closure K` admits a Riesz basis;
* conversely, the right-hand side of Theorem 1.1 is a property of the convex body `closure K`,
  and a Riesz basis for `L²(closure K)` is one for `L²(K)`;
* `d = 1` is handled by `RieszBases.OneDim`, `d = 2` by `sufficiency_dim_two`
  (`RieszBases/Planar/Polygon.lean`) and statement (B),
  and `d ≥ 3` by statements (A) and (B).
-/

open MeasureTheory Set

namespace RieszBases

/-- **Theorem 1.1** (with the definitions of `RieszBases.Defs`). Let `d ≥ 1` and let `K ⊆ ℝ^d` be a
convex set of positive measure. Then `K` admits a Riesz basis of exponentials if and only if the
closure of `K` is a centrally symmetric polytope whose facets are centrally symmetric. -/
theorem mainResult (d : ℕ) (hd : 1 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) (hK : Convex ℝ K)
    (hK₀ : 0 < volume K) :
    AdmitsRieszBasisOfExponentials K ↔
      IsPolytope (closure K) ∧ IsCentrallySymmetric (closure K) ∧
        ∀ F, IsFacet (closure K) F → IsCentrallySymmetric F := by
  by_cases hd2 : d ≤ 2
  · exact mainResult_le_two d hd hd2 K hK hK₀
  have hd3 : 3 ≤ d := by omega
  have hae : K =ᵐ[volume] closure K := ae_eq_closure hK
  have hint : (interior (closure K)).Nonempty := interior_closure_nonempty_of_volume_pos hK hK₀
  refine ⟨necessity d hd K hK hK₀,?_⟩
  · rintro ⟨hP, hsym, hfac⟩
    rw [admits_congr_ae hae]
    exact statementA d hd3 (closure K) hP hint hsym hfac

end RieszBases
