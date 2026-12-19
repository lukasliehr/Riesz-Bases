module

public import RieszBases.Necessity.Symmetric

@[expose] public section

/-!
# From a ridge inequality to symmetry of every facet

A facet is moved to the top supporting plane by a rotation. Its last n
coordinates form a full-dimensional polytope. This makes the existing
Minkowski uniqueness theorem applicable *inside* the facet.
-/

open MeasureTheory Set Module
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszBases

local notation:max "E^" n:max => EuclideanSpace ℝ (Fin n)

variable {m n : ℕ}

theorem IsPolytope.image_linear {K : Set (E^m)} (hp : IsPolytope K) (f : E^m →ₗ[ℝ] E^n) :
    IsPolytope (f '' K) := by
  classical
  obtain ⟨V, rfl⟩ := hp
  refine ⟨V.image f, ?_⟩
  rw [Finset.coe_image, f.image_convexHull]

theorem IsPolytope.exposed {K F : Set (E^m)} (hp : IsPolytope K) (hf : IsExposed ℝ K F) :
    IsPolytope F := by
  classical
  have hc := hf.isCompact hp.isCompact
  have hv := hf.convex hp.convex
  have hfin : (F.extremePoints ℝ).Finite := by
    obtain ⟨V, rfl⟩ := hp
    exact V.finite_toSet.subset
      (hf.isExtreme.extremePoints_subset_extremePoints.trans extremePoints_convexHull_subset)
  refine ⟨hfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have h := closure_convexHull_extremePoints hc hv
  rwa [(hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq, eq_comm] at h

theorem IsCentrallySymmetric.image_linear {K : Set (E^m)} (hs : IsCentrallySymmetric K)
    (f : E^m →ₗ[ℝ] E^n) : IsCentrallySymmetric (f '' K) := by
  obtain ⟨c, hc⟩ := hs
  refine ⟨f c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, hc x hx, by simp⟩

/-- An exposed set of codimension one is the maximizing set of a unit vector. -/
theorem IsFacet.unit_normal {K F : Set (E^(n+1))} (hf : IsFacet K F)
    (hint : (interior K).Nonempty) : ∃ u, ‖u‖ = 1 ∧ F = face K u := by
  obtain ⟨hne, he, hd⟩ := hf
  obtain ⟨f, hF⟩ := he hne
  let v := (InnerProductSpace.toDual ℝ (E^(n+1))).symm f
  have hv : ∀ x, ⟪v, x⟫ = f x := fun x => InnerProductSpace.toDual_symm_apply
  have hv0 : v ≠ 0 := by
    intro hz
    have e : F = K := by
      rw [hF]
      ext x
      simp only [mem_ofPred_eq, ← hv, hz, inner_zero_left, le_refl, implies_true, and_true]
    rw [e, affineSpan_eq_top_of_nonempty_interior (s := K)
      (hint.mono (interior_mono (subset_convexHull ℝ K))),
      AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hd
    omega
  have hp := inv_pos.mpr (norm_pos_iff.mpr hv0)
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv0, ?_⟩
  rw [hF]
  ext x
  simp only [face, mem_ofPred_eq, real_inner_smul_left, hv, mul_le_mul_iff_right₀ hp]

private def insertCoord (s : ℝ) : E^n →ᵃ[ℝ] E^(n+1) where
  toFun := consE s
  linear :=
    { toFun := consE 0
      map_add' := fun x y => by simpa using consE_add 0 0 x y
      map_smul' := fun c x => by simpa using consE_smul c 0 x }
  map_vadd' := fun x y => by simpa using consE_add 0 s y x

/-- Identification of the facet with a full-dimensional section. -/
theorem IsFacet.top_section {K F : Set (E^(n+1))} (hf : IsFacet K F)
    (hp : IsPolytope K) (hint : (interior K).Nonempty) :
    ∃ O : E^(n+1) ≃ₗᵢ[ℝ] E^(n+1),
      let C := O '' K
      let S := sec C (topE C)
      IsPolytope S ∧ (interior S).Nonempty ∧ O '' F = consE (topE C) '' S := by
  obtain ⟨u, hu, hF⟩ := hf.unit_normal hint
  let O := rotTo u
  let C := O '' K
  let S := sec C (topE C)
  have hc : IsConvexBody C := IsConvexBody.image_isometry ⟨hp.isCompact, hp.convex, hint⟩ O
  have hplane : O '' F = C ∩ {x | x 0 = topE C} := by
    rw [hF, image_face, show O u = e0 from rotTo_apply hu, face_e0_eq hc]
    rfl
  have hs : S = tailE '' (O '' F) := by rw [hplane]; exact IsConvexBody.sec_eq_image C _
  have hpoly : IsPolytope S := by
    rw [hs]
    exact ((hp.exposed hf.2.1).image_linear O.toLinearEquiv.toLinearMap).image_linear tailL
  have he : O '' F = consE (topE C) '' S := by
    rw [hplane]
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      change x 0 = topE C at hx0
      have hx' : consE (topE C) (tailE x) = x := by rw [← hx0, consE_tailE]
      exact ⟨tailE x, show consE (topE C) (tailE x) ∈ C by rwa [hx'], hx'⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, rfl⟩
  refine ⟨O, hpoly, ?_, he⟩
  change (interior S).Nonempty
  have hne : S.Nonempty := by rw [hs]; exact (hf.1.image _).image _
  apply hpoly.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty (k := ℝ)).mpr hne)).mp
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  let f := O.symm.toLinearEquiv.toLinearMap.toAffineMap.comp (insertCoord (topE C))
  have hfs : F = f '' S := by
    change F = (O.symm ∘ consE (topE C)) '' S
    rw [Set.image_comp, ← he, image_image]
    simp
  have hd := hf.2.2
  rw [hfs, direction_affineSpan, ← f.map_vectorSpan, Nat.add_sub_cancel] at hd
  rw [finrank_euclideanSpace_fin, direction_affineSpan]
  exact hd.ge.trans (Submodule.finrank_map_le _ _)

theorem IsCentrallySymmetric.cons_image {S : Set (E^n)} (h : IsCentrallySymmetric S) (s : ℝ) :
    IsCentrallySymmetric (consE s '' S) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨consE s c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, hc x hx, ?_⟩
  rw [two_smul, two_smul, sub_eq_add_neg, sub_eq_add_neg, ← consE_add]
  have hneg : -consE s x = consE (-s) (-x) := by
    refine ext_consE ?_ ?_ <;> rfl
  rw [hneg, ← consE_add, add_neg_cancel_right]

/-- End of Proposition 11.3. It suffices to compare the two ridge areas
of a top section in each unit tangential direction. -/
theorem facets_of_top_ridge_le (hn : 1 ≤ n) {K : Set (E^(n+2))}
    (hp : IsPolytope K) (hint : (interior K).Nonempty)
    (hr : ∀ O : E^(n+2) ≃ₗᵢ[ℝ] E^(n+2),
      let C := O '' K
      let S := sec C (topE C)
      (interior S).Nonempty → ∀ u, ‖u‖ = 1 → faceArea S u ≤ faceArea S (-u)) :
    ∀ F, IsFacet K F → IsCentrallySymmetric F := by
  intro F hf
  obtain ⟨O, hS, hsi, he⟩ := hf.top_section hp hint
  let C := O '' K
  let S := sec C (topE C)
  have hev : ∀ u, ‖u‖ = 1 → faceArea S u = faceArea S (-u) := by
    intro u hu
    exact le_antisymm (hr O hsi u hu) (by simpa using hr O hsi (-u) (by rwa [norm_neg]))
  have hsym : IsCentrallySymmetric S := by
    change IsPolytope S at hS
    change (interior S).Nonempty at hsi
    obtain ⟨V, hV⟩ := hS
    rw [hV] at hev hsi ⊢
    exact isCentrallySymmetric_of_faceArea_even hn hsi hev
  have hOF : IsCentrallySymmetric (O '' F) := by rw [he]; exact hsym.cons_image _
  have h := hOF.image_linear O.symm.toLinearEquiv.toLinearMap
  change IsCentrallySymmetric (O.symm '' (O '' F)) at h
  simpa [image_image] using h

end RieszBases
