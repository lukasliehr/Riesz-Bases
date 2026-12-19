module

public import RieszBases.Box
public import RieszBases.Convex

@[expose] public section

/-!
# The one-dimensional case

In `ℝ^1`, a nonempty compact convex set `C` is a segment `[a, b]`, equal to the set
`{x | a 0 ≤ x 0 ≤ b 0}` of points between its two endpoints. Consequently:

* `rhs_of_isCompact_convex_one`: every nonempty compact convex `C ⊆ ℝ^1` is a centrally symmetric
  polytope whose facets (points) are centrally symmetric;
* `admits_of_isCompact_convex_one`: every compact convex `C ⊆ ℝ^1` of positive measure admits a
  Riesz basis of exponentials (it is a box).
-/

open MeasureTheory Set

namespace RieszBases

local notation "E^" d => EuclideanSpace ℝ (Fin d)

/-- A point of `ℝ^1` is determined by its coordinate. -/
theorem ext_one {x y : E^1} (h : x 0 = y 0) : x = y := by
  ext i
  fin_cases i
  exact h

/-- In `ℝ^1`, a nonempty compact convex set is the segment between its two extreme points. -/
theorem exists_eq_segment_one {C : Set (E^1)} (hc : IsCompact C) (hcv : Convex ℝ C)
    (hne : C.Nonempty) :
    ∃ a b : E^1, a 0 ≤ b 0 ∧ C = {x | a 0 ≤ x 0 ∧ x 0 ≤ b 0} ∧ C = segment ℝ a b := by
  have hcont : Continuous fun x : E^1 => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  obtain ⟨a, ha, hamin'⟩ := hc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨b, hb, hbmax'⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  have hamin : ∀ x ∈ C, a 0 ≤ x 0 := fun x hx => isMinOn_iff.mp hamin' x hx
  have hbmax : ∀ x ∈ C, x 0 ≤ b 0 := fun x hx => isMaxOn_iff.mp hbmax' x hx
  have hab : a 0 ≤ b 0 := (hamin b hb).trans (hbmax b hb)
  have h1 : C ⊆ {x | a 0 ≤ x 0 ∧ x 0 ≤ b 0} := fun x hx => ⟨hamin x hx, hbmax x hx⟩
  have h2 : {x : E^1 | a 0 ≤ x 0 ∧ x 0 ≤ b 0} ⊆ segment ℝ a b := by
    rintro x ⟨hax, hxb⟩
    rcases hab.eq_or_lt with hab' | hab'
    · have : x = a := ext_one (le_antisymm (hab' ▸ hxb) hax)
      rw [this]
      exact left_mem_segment ℝ a b
    · rw [segment_eq_image_lineMap]
      refine ⟨(x 0 - a 0) / (b 0 - a 0), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ext_one ?_⟩
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
  have h3 : segment ℝ a b ⊆ C := hcv.segment_subset ha hb
  exact ⟨a, b, hab, h1.antisymm (h2.trans h3), (h1.trans h2).antisymm h3⟩

/-- A segment is centrally symmetric (about its midpoint). -/
theorem isCentrallySymmetric_segment {d : ℕ} (a b : E^d) :
    IsCentrallySymmetric (segment ℝ a b) := by
  refine ⟨(1 / 2 : ℝ) • (a + b), fun x hx => ?_⟩
  rw [segment_eq_image_lineMap] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  simp only [AffineMap.lineMap_apply_module, two_smul]
  module

/-- A segment is a polytope. -/
theorem isPolytope_segment {d : ℕ} (a b : E^d) : IsPolytope (segment ℝ a b) := by
  classical
  exact ⟨{a, b}, by rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]⟩

/-- In `ℝ^1`, facets are points, hence centrally symmetric. -/
theorem isCentrallySymmetric_of_isFacet_one {P F : Set (E^1)} (h : IsFacet P F) :
    IsCentrallySymmetric F := by
  obtain ⟨⟨x, hx⟩, -, hdim⟩ := h
  have hdim' : Module.finrank ℝ (vectorSpan ℝ F) = 0 := by rw [← direction_affineSpan, hdim]
  have hbot : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.1 hdim'
  rw [vectorSpan_eq_bot_iff_subsingleton] at hbot
  refine ⟨x, fun y hy => ?_⟩
  have := hbot hy hx
  subst this
  rw [two_smul, add_sub_cancel_right]
  exact hy

/-- The right-hand side of the main theorem holds for every nonempty compact convex set in
`ℝ^1`. -/
theorem rhs_of_isCompact_convex_one {C : Set (E^1)} (hc : IsCompact C) (hcv : Convex ℝ C)
    (hne : C.Nonempty) :
    IsPolytope C ∧ IsCentrallySymmetric C ∧ ∀ F, IsFacet C F → IsCentrallySymmetric F := by
  obtain ⟨a, b, -, -, hseg⟩ := exists_eq_segment_one hc hcv hne
  refine ⟨hseg ▸ isPolytope_segment a b, hseg ▸ isCentrallySymmetric_segment a b,
    fun F hF => isCentrallySymmetric_of_isFacet_one hF⟩

/-- Every compact convex set of positive measure in `ℝ^1` admits a Riesz basis of
exponentials. -/
theorem admits_of_isCompact_convex_one {C : Set (E^1)} (hc : IsCompact C) (hcv : Convex ℝ C)
    (h0 : 0 < volume C) : AdmitsRieszBasisOfExponentials C := by
  have hne : C.Nonempty := nonempty_of_measure_ne_zero h0.ne'
  obtain ⟨a, b, hab, hbox, -⟩ := exists_eq_segment_one hc hcv hne
  rcases hab.eq_or_lt with hab' | hab'
  · -- a degenerate segment is a point, which has measure zero
    have hsub : C.Subsingleton := by
      intro x hx y hy
      rw [hbox] at hx hy
      exact ext_one (by linarith [hx.1, hx.2, hy.1, hy.2])
    exact absurd (hsub.measure_zero volume) h0.ne'
  · have := admits_box (d := 1) (fun _ => a 0) (fun _ => b 0) (fun _ => hab')
    convert this using 2
    rw [hbox]
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro hx i
      fin_cases i
      exact hx
    · intro hx
      exact hx 0

end RieszBases
