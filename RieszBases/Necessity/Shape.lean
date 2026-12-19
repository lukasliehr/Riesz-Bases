module

public import RieszBases.OneDim
public import RieszBases.Necessity.Stationary
public import RieszBases.Necessity.Symmetric

@[expose] public section

/-!
# Necessary conditions and low-dimensional facets

* `exists_eq_segment_of_finrank_one`: a nonempty compact convex set whose affine hull is a line is
  a segment;
* `isCentrallySymmetric_of_isFacet_two`: facets of compact convex sets in the plane are segments,
  hence centrally symmetric;
* `prop_cones`: Proposition 8.1, proved in `RieszBases/Necessity/Stationary.lean` from
  Proposition 7.1 for the lattice;
-/

open Set Module
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszBases

/-- A nonempty compact convex set whose affine hull has dimension one is a segment. -/
theorem exists_eq_segment_of_finrank_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : Set E} (hc : IsCompact F) (hcv : Convex ℝ F) (hne : F.Nonempty)
    (hdim : finrank ℝ (affineSpan ℝ F).direction = 1) : ∃ p q : E, F = segment ℝ p q := by
  obtain ⟨u', hu'0, hspan⟩ := finrank_eq_one_iff'.1 hdim
  set u : E := (u' : E) with hu_def
  have hu0 : u ≠ 0 := fun h => hu'0 (Subtype.ext h)
  have hcont : Continuous fun y : E => ⟪u, y⟫ := continuous_const.inner continuous_id
  obtain ⟨p, hp, hpmin'⟩ := hc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨q, hq, hqmax'⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  have hpmin : ∀ y ∈ F, ⟪u, p⟫ ≤ ⟪u, y⟫ := fun y hy => isMinOn_iff.mp hpmin' y hy
  have hqmax : ∀ y ∈ F, ⟪u, y⟫ ≤ ⟪u, q⟫ := fun y hy => isMaxOn_iff.mp hqmax' y hy
  have hline : ∀ y ∈ F, ∃ t : ℝ, y = p + t • u := by
    intro y hy
    have hmem : y -ᵥ p ∈ (affineSpan ℝ F).direction :=
      AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy) (mem_affineSpan ℝ hp)
    obtain ⟨t, ht⟩ := hspan ⟨y -ᵥ p, hmem⟩
    refine ⟨t, ?_⟩
    have := congrArg Subtype.val ht
    simp only [SetLike.val_smul, vsub_eq_sub] at this
    rw [hu_def, this]
    abel
  have hu2 : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu0
  refine ⟨p, q, Subset.antisymm ?_ (hcv.segment_subset hp hq)⟩
  intro y hy
  obtain ⟨t, rfl⟩ := hline y hy
  obtain ⟨s, hs⟩ := hline q hq
  have h1 := hpmin _ hy
  have h2 := hqmax _ hy
  rw [hs] at h2
  simp only [inner_add_right, real_inner_smul_right] at h1 h2
  have ht0 : 0 ≤ t := by nlinarith
  have hts : t ≤ s := by nlinarith
  rcases (ht0.trans hts).eq_or_lt with hs0 | hs0
  · have : t = 0 := le_antisymm (hs0 ▸ hts) ht0
    subst this
    simpa using left_mem_segment ℝ p q
  · refine ⟨1 - t / s, t / s, by
      have : t / s ≤ 1 := (div_le_one hs0).2 hts
      linarith, div_nonneg ht0 hs0.le, by ring, ?_⟩
    rw [hs]
    have hc : t / s * s = t := div_mul_cancel₀ t hs0.ne'
    calc (1 - t / s) • p + (t / s) • (p + s • u) = p + (t / s * s) • u := by module
      _ = p + t • u := by rw [hc]

/-- In the plane, facets of compact convex sets are segments, hence centrally symmetric. -/
theorem isCentrallySymmetric_of_isFacet_two {K F : Set (EuclideanSpace ℝ (Fin 2))}
    (hKc : IsCompact K) (hKcv : Convex ℝ K) (hF : IsFacet K F) : IsCentrallySymmetric F := by
  obtain ⟨hne, hexp, hdim⟩ := hF
  obtain ⟨p, q, rfl⟩ := exists_eq_segment_of_finrank_one (hexp.isCompact hKc)
    (hexp.convex hKcv) hne hdim
  exact isCentrallySymmetric_segment p q

/-- **Proposition 8.1** (paper, Section 8). If a convex body `K ⊆ ℝ^d` admits a Riesz basis of
exponentials, then all radial cones of `K` are closed. Proved in
`RieszBases/Necessity/Stationary.lean` (`isClosed_radialCone_of_admits`). -/
theorem prop_cones (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hKc : IsCompact K) (hKcv : Convex ℝ K) (hint : (interior K).Nonempty)
    (h : AdmitsRieszBasisOfExponentials K) :
    ∀ x ∈ K, IsClosed (radialCone K x) :=
  isClosed_radialCone_of_admits hKc hKcv hint h

/-- The first two conclusions of (B), independent of the facet argument. -/
theorem necessary_shape (d : ℕ) (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hKc : IsCompact K) (hKcv : Convex ℝ K) (hint : (interior K).Nonempty)
    (h : AdmitsRieszBasisOfExponentials K) :
    IsPolytope K ∧ IsCentrallySymmetric K := by
  have hp : IsPolytope K := exists_finset_eq_convexHull_of_isClosed_radialCone hKc hKcv
    (prop_cones d K hKc hKcv hint h)
  exact ⟨hp, prop_symmetric d hd K hp hint h⟩

end RieszBases
