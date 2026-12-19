module

public import RieszBases.Sufficiency.Geometry.Facets

@[expose] public section

/-!
# Translating the polytope to its center

Translations preserve the exposed facets, their dimensions and central
symmetry. The origin is an interior point of any symmetric convex set
with nonempty interior.
-/

open Filter Topology Set Module

noncomputable section

namespace RieszBases.Construction

local notation:max "Space" d:max => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {P F : Set (Space d)}

/-- Translate without requiring a pointwise action on sets. -/
def move (c : Space d) (P : Set (Space d)) := (fun x => c+x) '' P

theorem mem_move {x c : Space d} : x ∈ move c P ↔ x - c ∈ P := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [add_sub_cancel_left]
  · exact fun h => ⟨_,h,by abel⟩

theorem move_back (c : Space d) (P : Set (Space d)) : move (-c) (move c P) = P := by
  ext x
  rw [mem_move,mem_move,sub_neg_eq_add,add_sub_cancel_right]

theorem move_polytope (c : Space d) (hp : IsPolytope P) : IsPolytope (move c P) := by
  classical
  obtain ⟨V,rfl⟩ := hp
  refine ⟨V.image (fun x => c+x), ?_⟩
  rw [Finset.coe_image]
  exact (AffineEquiv.constVAdd ℝ (Space d) c).toAffineMap.image_convexHull _

theorem move_symmetric (c : Space d) (hs : IsCentrallySymmetric P) :
    IsCentrallySymmetric (move c P) := by
  obtain ⟨p,hp⟩ := hs
  refine ⟨c+p,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,hp x hx,by simp only [two_smul]; abel⟩

theorem move_vectorSpan (c : Space d) (F : Set (Space d)) :
    vectorSpan ℝ (move c F) = vectorSpan ℝ F := by
  have he := (AffineEquiv.constVAdd ℝ (Space d) c).toAffineMap.map_vectorSpan (s := F)
  change Submodule.map (LinearMap.id : Space d →ₗ[ℝ] Space d) (vectorSpan ℝ F) =
    vectorSpan ℝ (move c F) at he
  rw [Submodule.map_id] at he
  exact he.symm

theorem move_facet (c : Space d) (hf : IsFacet P F) : IsFacet (move c P) (move c F) := by
  obtain ⟨hn,hx,hd⟩ := hf
  obtain ⟨l,hl⟩ := hx hn
  refine ⟨hn.image _,?_,?_⟩
  · intro _
    refine ⟨l,Set.ext fun x => ?_⟩
    rw [mem_move,hl]
    constructor
    · rintro ⟨h,hmax⟩
      refine ⟨mem_move.mpr h,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      have hh := hmax y hy
      rw [map_sub] at hh
      rw [map_add]
      linarith
    · rintro ⟨h,hmax⟩
      refine ⟨mem_move.mp h,fun y hy => ?_⟩
      have hh := hmax (c+y) ⟨y,hy,rfl⟩
      rw [map_add] at hh
      rw [map_sub]
      linarith
  · rwa [direction_affineSpan,move_vectorSpan,← direction_affineSpan]

theorem move_facets_symmetric (c : Space d)
    (hs : ∀ F, IsFacet P F → IsCentrallySymmetric F) :
    ∀ F, IsFacet (move c P) F → IsCentrallySymmetric F := by
  intro F hf
  have hh := move_facet (-c) hf
  rw [move_back] at hh
  have h := move_symmetric c (hs _ hh)
  rwa [show move c (move (-c) F) = F by simpa using move_back (-c) F] at h

theorem zero_interior (hP : Convex ℝ P) (hs : ∀ x ∈ P, -x ∈ P) (hi : (interior P).Nonempty) :
    (0 : Space d) ∈ interior P := by
  obtain ⟨x,hx⟩ := hi
  have hc : Continuous (fun y : Space d => (2 : ℝ) • y + x) := by fun_prop
  have ht : Tendsto (fun y : Space d => (2 : ℝ) • y + x) (𝓝 0) (𝓝 x) := by
    simpa only [smul_zero,zero_add] using hc.tendsto 0
  rw [mem_interior_iff_mem_nhds]
  refine (ht.eventually (mem_interior_iff_mem_nhds.mp hx)).mono fun y hy => ?_
  have h := hP (show (2 : ℝ) • y + x ∈ P from hy) (hs _ (interior_subset hx))
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  rwa [show (1/2 : ℝ) • ((2 : ℝ) • y + x) + (1/2 : ℝ) • -x = y by module] at h

theorem center_polytope (hp : IsPolytope P) (hi : (interior P).Nonempty)
    (hs : IsCentrallySymmetric P) :
    ∃ c : Space d, IsPolytope (move c P) ∧ (0 : Space d) ∈ interior (move c P) ∧
      ∀ x ∈ move c P, -x ∈ move c P := by
  obtain ⟨c,hc⟩ := hs
  have hneg : ∀ x ∈ move (-c) P, -x ∈ move (-c) P := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, hc x hx, by rw [two_smul,neg_add_rev,neg_neg]; abel⟩
  have hi' : (interior (move (-c) P)).Nonempty := by
    have hh := hi.image (Homeomorph.addLeft (-c))
    rw [Homeomorph.image_interior] at hh
    exact hh
  have hp' := move_polytope (-c) hp
  exact ⟨-c,hp',zero_interior hp'.convex hneg hi',hneg⟩

theorem admits_move_iff (c : Space d) (P : Set (Space d)) :
    AdmitsRieszBasisOfExponentials (move c P) ↔ AdmitsRieszBasisOfExponentials P := by
  have h := admits_image_affine_iff (ContinuousLinearEquiv.refl ℝ (Space d)) c P
  simpa only [ContinuousLinearEquiv.refl_apply,move,add_comm _ c] using h

end RieszBases.Construction
