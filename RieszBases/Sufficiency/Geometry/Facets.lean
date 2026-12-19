module

public import RieszBases.Geometry.HRep
public import RieszBases.Box

@[expose] public section

/-!
# Normalizing the facet inequalities for sufficiency

A symmetric body containing zero in its interior has a symmetric polar.
The extreme points of that polar are an irredundant system of normals.
We construct a point of each facet which satisfies every other inequality
strictly, and identify the facet's affine direction with the kernel.
-/

open Filter Topology Set Module Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

local notation:max "Space" d:max => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {P : Set (Space d)} {n : Space d}

def wall (P : Set (Space d)) (n : Space d) : Set (Space d) :=
  {x | x ∈ P ∧ ⟪n,x⟫ = 1}

/-- Irredundant symmetric half-space data. -/
structure Faceted (P : Set (Space d)) where
  D : Finset (Space d)
  compact : IsCompact P
  sym : ∀ x ∈ P, -x ∈ P
  neg : ∀ u ∈ D, -u ∈ D
  mem : ∀ x, x ∈ P ↔ ∀ u ∈ D, ⟪u,x⟫ ≤ 1
  clean : ∀ u ∈ D, ∃ x, ⟪u,x⟫ = 1 ∧ ∀ w ∈ D, w ≠ u → ⟪w,x⟫ < 1

namespace Faceted

variable (B : Faceted P)

include B in
theorem origin : (0 : Space d) ∈ P := (B.mem _).mpr fun _ _ => by simp

include B in
theorem convex : Convex ℝ P := by
  intro x hx y hy a b ha hb he
  apply (B.mem _).mpr
  intro u hu
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact (add_le_add (mul_le_mul_of_nonneg_left ((B.mem _).mp hx _ hu) ha)
    (mul_le_mul_of_nonneg_left ((B.mem _).mp hy _ hu) hb)).trans (by linarith)

theorem eventually_strict {x : Space d} {s : Finset (Space d)}
    (hs : ∀ u ∈ s, ⟪u,x⟫ < 1) :
    ∀ᶠ y in 𝓝 x, ∀ u ∈ s, ⟪u,y⟫ < 1 := by
  rw [eventually_all_finset]
  intro u hu
  have hc : Continuous (fun y : Space d => ⟪u,y⟫) := continuous_const.inner continuous_id
  exact hc.continuousAt.eventually_lt continuousAt_const (hs _ hu)

theorem interior_of_strict {x : Space d} (hs : ∀ u ∈ B.D, ⟪u,x⟫ < 1) :
    x ∈ interior P := by
  rw [mem_interior_iff_mem_nhds]
  exact (eventually_strict hs).mono fun y hy => (B.mem _).mpr fun u hu => (hy u hu).le

include B in
theorem origin_interior : (0 : Space d) ∈ interior P :=
  B.interior_of_strict (fun _ _ => by simp)

theorem clean_iff {x : Space d} (hn : n ∈ B.D)
    (hs : ∀ u ∈ B.D, u ≠ n → ⟪u,x⟫ < 1) :
    ∀ᶠ y in 𝓝 x, y ∈ P ↔ ⟪n,y⟫ ≤ 1 := by
  have hh : ∀ u ∈ B.D.erase n, ⟪u,x⟫ < 1 := fun u hu =>
    hs u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1
  filter_upwards [eventually_strict hh] with y hy
  rw [B.mem]
  refine ⟨fun h => h _ hn, fun h u hu => ?_⟩
  rcases eq_or_ne u n with rfl | hne
  · exact h
  · exact (hy u (Finset.mem_erase.mpr ⟨hne,hu⟩)).le

/-- Each selected normal defines a facet in the original Lean sense. -/
theorem isFacet (hn : n ∈ B.D) : IsFacet P (wall P n) := by
  obtain ⟨x,hx,hs⟩ := B.clean n hn
  have hloc := B.clean_iff hn hs
  have hxw : x ∈ wall P n := ⟨hloc.self_of_nhds.mpr hx.le,hx⟩
  let L := (innerSL ℝ n).toLinearMap
  have hker : (affineSpan ℝ (wall P n)).direction = LinearMap.ker L := by
    refine le_antisymm ?_ ?_
    · rw [direction_affineSpan,vectorSpan_def,Submodule.span_le]
      rintro _ ⟨p,hp,q,hq,rfl⟩
      change ⟪n,p -ᵥ q⟫ = 0
      rw [vsub_eq_sub,inner_sub_right,hp.2,hq.2,sub_self]
    · intro v hv
      change ⟪n,v⟫ = 0 at hv
      have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
        simpa only [zero_smul,add_zero] using hc.tendsto 0
      have hh := ht.eventually hloc
      obtain ⟨t,he,ht0⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)))).exists
      have hpos : 0 < t := ht0
      have h1 : ⟪n,x + t • v⟫ = 1 := by rw [inner_add_right, real_inner_smul_right,hv,hx]; ring
      have hw : x + t • v ∈ wall P n := ⟨he.mpr h1.le,h1⟩
      have hd := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hw) (mem_affineSpan ℝ hxw)
      rw [vsub_eq_sub,add_sub_cancel_left] at hd
      simpa only [smul_smul,inv_mul_cancel₀ hpos.ne',one_smul] using
        (affineSpan ℝ (wall P n)).direction.smul_mem t⁻¹ hd
  refine ⟨⟨x,hxw⟩, ?_, ?_⟩
  · intro _
    refine ⟨innerSL ℝ n, Set.ext fun y => ?_⟩
    change (y ∈ P ∧ ⟪n,y⟫ = 1) ↔ y ∈ P ∧ ∀ z ∈ P, ⟪n,z⟫ ≤ ⟪n,y⟫
    exact ⟨fun hy => ⟨hy.1,fun z hz => hy.2.symm ▸ (B.mem z).mp hz n hn⟩,
      fun hy => ⟨hy.1,le_antisymm ((B.mem y).mp hy.1 n hn) (hx ▸ hy.2 x hxw.1)⟩⟩
  · have hr : L.range = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      exact fun t => ⟨t • x,show ⟪n,t • x⟫ = t by rw [real_inner_smul_right,hx,mul_one]⟩
    have h := L.finrank_range_add_finrank_ker
    rw [hr,finrank_top,finrank_self,finrank_euclideanSpace_fin] at h
    rw [hker]
    omega

end Faceted

theorem polar_extreme_neg {V : Finset (Space d)}
    (hs : ∀ x ∈ convexHull ℝ (V : Set (Space d)), -x ∈ convexHull ℝ (V : Set (Space d)))
    (hn : n ∈ (polarSet V).extremePoints ℝ) : -n ∈ (polarSet V).extremePoints ℝ := by
  have hg (x : Space d) (hx : x ∈ polarSet V) : -x ∈ polarSet V := by
    apply mem_polarSet_iff.mpr
    intro v hv
    rw [inner_neg_left, ← inner_neg_right]
    exact mem_polarSet_iff.mp hx _ (hs _ hv)
  refine ⟨hg n hn.1,?_⟩
  rintro a ha b hb ⟨t,u,ht,hu,htu,he⟩
  have he' : n ∈ openSegment ℝ (-a) (-b) := by
    refine ⟨t,u,ht,hu,htu,?_⟩
    rw [smul_neg,smul_neg,← neg_add,he,neg_neg]
  have h := hn.2 (hg _ ha) (hg _ hb) he'
  exact neg_injective (by rw [neg_neg]; exact h)

theorem exists_faceted (hp : IsPolytope P) (h0 : (0 : Space d) ∈ interior P)
    (hs : ∀ x ∈ P, -x ∈ P) : Nonempty (Faceted P) := by
  classical
  have hc := hp.isCompact
  obtain ⟨V,rfl⟩ := hp
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ h0
  have he := eq_setOf_extremePoints_polar hr (hball.trans interior_subset)
  let D := (finite_extremePoints_polarSet V).toFinset.erase 0
  have hd (u : Space d) : u ∈ D ↔ u ≠ 0 ∧ u ∈ (polarSet V).extremePoints ℝ := by
    simp [D]
  have hn : ∀ u ∈ D, -u ∈ D := by
    intro u hu
    exact (hd _).mpr ⟨neg_ne_zero.mpr ((hd _).mp hu).1,polar_extreme_neg hs ((hd _).mp hu).2⟩
  refine ⟨⟨D,hc,hs,hn,?_,?_⟩⟩
  · intro y
    rw [he]
    refine ⟨fun h u hu => h u ((hd u).mp hu).2,fun h u hu => ?_⟩
    rcases eq_or_ne u 0 with rfl | hne
    · simp
    · exact h u ((hd u).mpr ⟨hne,hu⟩)
  · intro n hnD
    obtain ⟨hn0,hnext⟩ := (hd n).mp hnD
    let T := (D : Set (Space d)) \ {n}
    have htf : T.Finite := D.finite_toSet.sdiff
    have hsub : T ⊆ polarSet V \ {n} :=
      fun x hx => ⟨((hd _).mp hx.1).2.1,hx.2⟩
    have hnot : n ∉ convexHull ℝ T :=
      fun h => ((convex_polarSet V).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hnext).2
        (convexHull_mono hsub h)
    obtain ⟨f,c,hfc,hcfn⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ T) (htf.isCompact_convexHull (𝕜 := ℝ)).isClosed hnot
    have hneg : -n ∈ T := by
      refine ⟨hn _ hnD,fun h => hn0 ?_⟩
      ext i
      have hh := congrArg (fun z : Space d => z i) (show -n = n from h)
      simp only [PiLp.neg_apply] at hh
      simp only [PiLp.zero_apply]; linarith
    have hh := hfc _ (subset_convexHull ℝ T hneg)
    rw [map_neg] at hh
    have hp : 0 < f n := by linarith
    let z := (InnerProductSpace.toDual ℝ _).symm f
    have hx (u : Space d) : ⟪u,(f n)⁻¹ • z⟫ = (f n)⁻¹ * f u := by
      rw [real_inner_smul_right,real_inner_comm]
      exact congrArg ((f n)⁻¹ * ·) InnerProductSpace.toDual_symm_apply
    refine ⟨(f n)⁻¹ • z,by rw [hx,inv_mul_cancel₀ hp.ne'],fun w hw hne => ?_⟩
    rw [hx,inv_mul_lt_iff₀ hp,mul_one]
    exact (hfc w (subset_convexHull ℝ T ⟨hw,hne⟩)).trans hcfn

end RieszBases.Construction
