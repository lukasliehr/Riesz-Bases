module

public import RieszBases.Sufficiency.Criterion.Rank

@[expose] public section

/-!
# Resolving the physical coordinates on each pattern

We construct a linear map on Laurent polynomials whose three outputs
are the retained coordinates and the two kernel coordinates. The map
depends only on the two lattice sets, not on the base point itself.
-/
open Set MeasureTheory Module AddMonoidAlgebra

noncomputable section
namespace RieszBases.Criterion

open Relations

variable {d N : ℕ} {P A Z : Set (Space d)}

theorem sites_mono {D E : Set (Index d)} (h : D ⊆ E) : sites D ≤ sites E :=
  fun _ hf => Supported.mono hf h

namespace Patch

variable (H : Patch N P A Z)

theorem image_sites (D : Set (Index d)) :
    Submodule.map H.evaluate (sites D) = Submodule.span ℂ (Steps.mono H '' D) := by
  rw [sites_eq_span,Submodule.map_span,Set.image_image]
  simp only [atom,evaluate_mono]

def assemble (y : Space d) :
    (sites (H.select (fibre N P y)) × sites (fibre N A y) × sites (fibre N A y))
      →ₗ[ℂ] sites (fibre N P y) where
  toFun p := ⟨p.1.val + (H.p * p.2.1.val + H.q * p.2.2.val),
    (sites _).add_mem (sites_mono (H.select_subset _) p.1.property)
      (H.supported_pair y p.2.1.property p.2.2.property)⟩
  map_add' := by
    intro x z
    apply Subtype.ext
    simp [mul_add]; abel
  map_smul' := by
    intro c x
    apply Subtype.ext
    simp [smul_add]

theorem assemble_surjective (hz : P ⊆ Z) (y : Space d) :
    Function.Surjective (H.assemble y) := by
  intro f
  have he : H.evaluate f.val ∈ Submodule.map H.evaluate (sites (H.select (fibre N P y))) := by
    rw [image_sites,H.select_span,← image_sites]
    exact ⟨f.val,f.property,rfl⟩
  obtain ⟨g,hg,hge⟩ := he
  let z : sites (fibre N P y) := ⟨g,sites_mono (H.select_subset _) hg⟩
  have hk : f - z ∈ LinearMap.ker (H.restrictEval y) := by
    change H.evaluate (f.val - g) = 0
    rw [map_sub,hge,sub_self]
  obtain ⟨p,hp⟩ := (H.kernelMap_bijective y hz).2 ⟨_,hk⟩
  refine ⟨(⟨g,hg⟩,p),?_⟩
  have h : H.p * p.1.val + H.q * p.2.val = f.val - g :=
    congrArg (fun q : LinearMap.ker (H.restrictEval y) => q.val.val) hp
  apply Subtype.ext
  change g + (H.p * p.1.val + H.q * p.2.val) = f.val
  rw [h,add_sub_cancel]

theorem assemble_bijective (hz : P ⊆ Z) (y : Space d)
    (hp : (fibre N P y).Finite) (ha : (fibre N A y).Finite) :
    Function.Bijective (H.assemble y) := by
  have hs := hp.subset (H.select_subset _)
  have := sites_finite hs
  have := sites_finite ha
  have := sites_finite hp
  have h := H.assemble_surjective hz y
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr h,h⟩
  rw [Module.finrank_prod,Module.finrank_prod,sites_rank hs,sites_rank ha,sites_rank hp,
    H.select_ncard _ hp,← two_mul]
  exact H.initial_rank y hz hp ha

abbrev Triple (d : ℕ) := Poly d × Poly d × Poly d

def Solves (D B : Set (Index d)) (R : Poly d →ₗ[ℂ] Triple d) : Prop :=
  (∀ f, Supported D f →
    Supported (H.select D) (R f).1 ∧ Supported B (R f).2.1 ∧ Supported B (R f).2.2 ∧
    f = (R f).1 + (H.p * (R f).2.1 + H.q * (R f).2.2)) ∧
  (∀ f g h, Supported (H.select D) f → Supported B g → Supported B h →
    R (f + (H.p * g + H.q * h)) = (f,g,h))

theorem exists_resolver (hz : P ⊆ Z) (y : Space d)
    (hp : (fibre N P y).Finite) (ha : (fibre N A y).Finite) :
    ∃ R, H.Solves (fibre N P y) (fibre N A y) R := by
  let E := LinearEquiv.ofBijective (H.assemble y) (H.assemble_bijective hz y hp ha)
  let F := (sites (H.select (fibre N P y))).subtype.prodMap
    ((sites (fibre N A y)).subtype.prodMap (sites (fibre N A y)).subtype)
  obtain ⟨R,hR⟩ := LinearMap.exists_extend (F.comp E.symm.toLinearMap)
  have he (f : sites (fibre N P y)) : R f.val = F (E.symm f) :=
    LinearMap.congr_fun hR f
  refine ⟨R,?_,?_⟩
  · intro f hf
    let x : sites (fibre N P y) := ⟨f,hf⟩
    rw [show R f = F (E.symm x) from he x]
    exact ⟨(E.symm x).1.property,(E.symm x).2.1.property,(E.symm x).2.2.property,
      congrArg Subtype.val (E.apply_symm_apply x).symm⟩
  · intro f g h hf hg hh
    let a : sites (H.select (fibre N P y)) × sites (fibre N A y) × sites (fibre N A y) :=
      (⟨f,hf⟩,⟨g,hg⟩,⟨h,hh⟩)
    change R (E a).val = F a
    rw [he,E.symm_apply_apply]

open scoped Classical in
def resolver (D B : Set (Index d)) :=
  if h : ∃ R, H.Solves D B R then h.choose else 0

theorem resolver_spec (hz : P ⊆ Z) (y : Space d)
    (hp : (fibre N P y).Finite) (ha : (fibre N A y).Finite) :
    H.Solves (fibre N P y) (fibre N A y) (H.resolver (fibre N P y) (fibre N A y)) := by
  have h := H.exists_resolver hz y hp ha
  rw [resolver,dite_eq_left h]
  exact h.choose_spec

end Patch
end RieszBases.Criterion
