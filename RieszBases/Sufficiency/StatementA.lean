module

public import RieszBases.Sufficiency.Geometry.Finish
public import RieszBases.Sufficiency.Subdivision.Result
public import RieszBases.Sufficiency.GraphRun.All
public import RieszBases.Sufficiency.Geometry.Families
public import RieszBases.Sufficiency.Cuts.Result

@[expose] public section

/-!
# Sufficiency from the geometric plan of Section 6

The box decomposition and its two finite runs give the input to
the coordinate-cut realization and the folded synthesis criterion.
-/

open MeasureTheory

namespace RieszBases

local notation:max "E^" n:max => EuclideanSpace ℝ (Fin n)

/-- An affine copy of the unit cube. -/
def IsParallelotope {d : ℕ} (P : Set (E^d)) : Prop :=
  ∃ (A : E^d ≃L[ℝ] E^d) (b : E^d), P = (fun x => A x + b) '' unitCube d

theorem IsParallelotope.admits {d : ℕ} {P : Set (E^d)} (h : IsParallelotope P) :
    AdmitsRieszBasisOfExponentials P := by
  obtain ⟨A, b, rfl⟩ := h
  exact admits_image_affine A b admits_unitCube

/-- The plan of §6 for a normalized polytope with an oblique facet. -/
theorem plans_of_normal (d : ℕ) (hd : 3 ≤ d) (P : Set (E^d))
    (B : Construction.Normal P) (ho : ∃ n ∈ B.D, Construction.Oblique n)
    {η : ℝ} (C : Construction.Centers B η) : Construction.Plans C := by
  obtain ⟨f⟩ := B.families (by omega)
  apply Construction.plans_of_decompositions hd C
  · exact fun _ hρ => Construction.Subdivision.exists_decomposition hd B ho f hρ
  · intro ρ D a c r R ha hc hr hR
    exact Construction.GraphRun.all D hd C ha hc hr hR _

theorem programs_of_normal (d : ℕ) (hd : 3 ≤ d) (P : Set (E^d))
    (B : Construction.Normal P) (ho : ∃ n ∈ B.D, Construction.Oblique n)
    {η : ℝ} (C : Construction.Centers B η) : Construction.Programs B C :=
  Construction.programs_of_plans (Cuts.realization hd C) (plans_of_normal d hd P B ho C)

/-- **Statement (A)** (paper, Sections 3–6). Let `d ≥ 3` and let `P ⊆ ℝ^d` be a centrally symmetric
polytope with nonempty interior whose facets are centrally symmetric. Then `P` admits a Riesz basis
of exponentials. -/
theorem statementA (d : ℕ) (hd : 3 ≤ d) (P : Set (EuclideanSpace ℝ (Fin d)))
    (hP : IsPolytope P) (hint : (interior P).Nonempty) (hsym : IsCentrallySymmetric P)
    (hfac : ∀ F, IsFacet P F → IsCentrallySymmetric F) :
    AdmitsRieszBasisOfExponentials P := by
  by_cases hbox : IsParallelotope P
  · exact hbox.admits
  exact Construction.sufficiency_of_programs hd hP hint hsym hfac (programs_of_normal d hd)

end RieszBases
