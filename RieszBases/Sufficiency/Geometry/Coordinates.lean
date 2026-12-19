module

public import RieszBases.Sufficiency.Geometry.Centering
public import RieszBases.Sufficiency.Relations.Locus

@[expose] public section

/-!
# Choosing coordinate facet normals

An independent subfamily of the polar vertices gives a basis. Apply
the transpose map to the body, which pulls this subfamily back to the
coordinate covectors. The selected facets still have their centers.
-/

open Filter Topology Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)}

/-- Coordinate normal form, with central symmetry of the defining facets. -/
structure Normal (P : Set (Space d)) extends Faceted P where
  axes : ∀ i, dir i ∈ D
  paired : ∀ u ∈ D, IsCentrallySymmetric (wall P u)

namespace Faceted

variable (B : Faceted P)

theorem span : Submodule.span ℝ (B.D : Set (Space d)) = ⊤ := by
  by_contra h
  have hn : (Submodule.span ℝ (B.D : Set (Space d)))ᗮ ≠ ⊥ :=
    fun he => h (Submodule.orthogonal_eq_bot_iff.mp he)
  obtain ⟨v,hv,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hall (t : ℝ) : t • v ∈ P := by
    apply (B.mem _).mpr
    intro n hn
    have hm : n ∈ Submodule.span ℝ (B.D : Set (Space d)) := Submodule.subset_span hn
    rw [real_inner_smul_right,Submodule.inner_right_of_mem_orthogonal hm hv,mul_zero]
    exact zero_le_one
  obtain ⟨C,hC⟩ := B.compact.exists_bound_of_continuousOn (continuous_id.continuousOn :
    ContinuousOn (fun x : Space d => x) P)
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC _ B.origin)
  have hp := norm_pos_iff.mpr h0
  have h1 := hC _ (hall ((C+1)/‖v‖))
  rw [id_eq,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne'] at h1
  linarith

theorem basis_change :
    ∃ W : Space d ≃L[ℝ] Space d, ∀ i, W (dir i) ∈ B.D := by
  classical
  obtain ⟨T,ht,hspan,hi⟩ := exists_linearIndependent ℝ (B.D : Set (Space d))
  have hf : T.Finite := B.D.finite_toSet.subset ht
  let _ := hf.fintype
  let b := Basis.mk hi (by rw [Subtype.range_coe,hspan,B.span])
  let a := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let e : Fin d ≃ T := Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_basis b, finrank_euclideanSpace_fin,Fintype.card_fin])
  refine ⟨(a.equiv b e).toContinuousLinearEquiv, fun i => ?_⟩
  have hai : dir i = a i := (EuclideanSpace.basisFun_apply _ _ i).symm
  change a.equiv b e (dir i) ∈ B.D
  rw [hai, Basis.equiv_apply]
  unfold b
  rw [Basis.mk_apply]
  exact ht (e i).property

theorem transpose (W : Space d ≃L[ℝ] Space d) :
    ∃ T : Space d ≃L[ℝ] Space d, ∀ n x, ⟪n,T x⟫ = ⟪W n,x⟫ := by
  let A := ContinuousLinearMap.adjoint W.toContinuousLinearMap
  have hA (n x : Space d) : ⟪n,A x⟫ = ⟪W n,x⟫ :=
    ContinuousLinearMap.adjoint_inner_right W.toContinuousLinearMap _ _
  have hi : Function.Injective A := by
    intro x y he
    obtain ⟨u,hu⟩ := W.surjective (x-y)
    have h : ⟪x-y,x-y⟫ = 0 := by
      nth_rw 1 [← hu]
      rw [inner_sub_right, ← hA, ← hA, he, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h)
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) rfl).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),hA⟩

include B in
theorem normalize (hfac : ∀ F, IsFacet P F → IsCentrallySymmetric F) :
    ∃ T : Space d ≃L[ℝ] Space d, Nonempty (Normal (T '' P)) := by
  classical
  obtain ⟨W,hW⟩ := B.basis_change
  obtain ⟨T,hT⟩ := transpose W
  let D := B.D.image W.symm
  have hd (u : Space d) : u ∈ D ↔ W u ∈ B.D := by
    constructor
    · intro hu
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      rwa [W.apply_symm_apply]
    · exact fun hu => Finset.mem_image.mpr ⟨W u,hu,W.symm_apply_apply _⟩
  have hmem (x : Space d) : T x ∈ T '' P ↔ x ∈ P := T.injective.mem_set_image
  refine ⟨T,⟨{
    D := D
    compact := B.compact.image T.continuous
    sym := ?_
    neg := ?_
    mem := ?_
    clean := ?_
    axes := fun i => (hd _).mpr (hW i)
    paired := ?_ }⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,B.sym _ hx,map_neg _ _⟩
  · intro u hu
    rw [hd,map_neg]
    exact B.neg _ ((hd _).mp hu)
  · intro z
    obtain ⟨x,rfl⟩ := T.surjective z
    rw [hmem,B.mem]
    constructor
    · intro h n hn
      rw [hT]
      exact h _ ((hd _).mp hn)
    · intro h n hn
      have hh := h (W.symm n) ((hd _).mpr (by rwa [W.apply_symm_apply]))
      rwa [hT,W.apply_symm_apply] at hh
  · intro u hu
    obtain ⟨x,hx,hs⟩ := B.clean (W u) ((hd _).mp hu)
    refine ⟨T x,by rwa [hT],fun n hn hne => ?_⟩
    rw [hT]
    exact hs _ ((hd _).mp hn) (W.injective.ne hne)
  · intro u hu
    have hs := hfac _ (B.isFacet ((hd u).mp hu))
    obtain ⟨c,hc⟩ := hs
    refine ⟨T c,?_⟩
    rintro z hz
    obtain ⟨x,rfl⟩ := T.surjective z
    have hxu : x ∈ wall P (W u) := ⟨(hmem _).mp hz.1,(hT u x).symm.trans hz.2⟩
    have h := hc x hxu
    rw [← map_nsmul,← map_sub]
    exact ⟨(hmem _).mpr h.1,(hT _ _).trans h.2⟩

end Faceted

/-- It suffices to construct the exponential basis for bodies in normal form. -/
theorem admits_of_normal (hp : IsPolytope P) (hi : (interior P).Nonempty)
    (hs : IsCentrallySymmetric P) (hf : ∀ F, IsFacet P F → IsCentrallySymmetric F)
    (h : ∀ Q : Set (Space d), Normal Q → AdmitsRieszBasisOfExponentials Q) :
    AdmitsRieszBasisOfExponentials P := by
  obtain ⟨c,hc,h0,hneg⟩ := center_polytope hp hi hs
  obtain ⟨B⟩ := exists_faceted hc h0 hneg
  obtain ⟨T,⟨H⟩⟩ := B.normalize (move_facets_symmetric c hf)
  apply (admits_move_iff c P).mp
  apply (admits_image_affine_iff T 0 _).mp
  simpa only [add_zero] using h _ H

end RieszBases.Construction
