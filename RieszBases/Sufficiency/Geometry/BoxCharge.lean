module

public import RieszBases.Sufficiency.Geometry.Charge
public import RieszBases.Sufficiency.Geometry.Reduce
public import RieszBases.Sufficiency.Cuts.Data

@[expose] public section

/-!
# Rectangular sets have zero charge

Use the finite set of lattice sheets meeting a bounded set over the
fundamental cell. This also handles representatives equal to a rectangular
set only almost everywhere. Negating the coordinates exchanges closed
and open thresholds, at a cost of finitely many null hyperplanes.
-/

open Filter MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion Cuts

variable {N d : ℕ} {S T : Set (Space d)}

/-- Any affine hyperplane with a nonzero normal is null. -/
theorem ae_inner_ne {n : Space d} (hn : n ≠ 0) (t : ℝ) :
    ∀ᵐ x ∂volume, ⟪n,x⟫ ≠ t := by
  let L := (innerSL ℝ n).toLinearMap
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro he
    have hh : n ∈ LinearMap.ker L := he.symm ▸ (Submodule.mem_top : n ∈ (⊤ : Submodule ℝ _))
    exact hn (inner_self_eq_zero.mp (show ⟪n,n⟫ = 0 from hh))
  have hz : ∀ᵐ x ∂volume, ⟪n,x⟫ ≠ 0 := by
    apply ae_iff.mpr
    exact measure_mono_null (fun x hx => (show ⟪n,x⟫ = 0 from not_not.mp hx))
      (Measure.addHaar_submodule volume _ hk)
  let p := (t/⟪n,n⟫) • n
  have he : ⟪n,p⟫ = t := by
    unfold p
    rw [real_inner_smul_right,div_mul_cancel₀ _ (real_inner_self_pos.mpr hn).ne']
  filter_upwards [(measurePreserving_sub_right volume p).quasiMeasurePreserving.ae hz]
    with x hx h
  exact hx (by rw [inner_sub_right,h,he,sub_self])

theorem ae_coord_ne (i : Fin d) (a : ℝ) : ∀ᵐ x : Space d ∂volume, x i ≠ a := by
  have hn : Relations.dir i ≠ 0 := by
    intro h
    have he := congrArg (fun z : Space d => z i) h
    simp [Relations.dir] at he
  simpa only [dir_inner] using ae_inner_ne hn a

theorem boxStep_cube0 (d : ℕ) (a : ℝ) : BoxStep (cube0 d a) := by
  refine ⟨cube0_bounded d a, Folding.boxIco (fun _ => -a) (fun _ => a), ?_,
    Folding.rectangular_boxIco _ _⟩
  simpa only [cube0,box,abs_le] using
    (Folding.boxIco_ae_eq_box (d := d) (fun _ => -a) (fun _ => a)).symm

theorem boxStep_move (t : Space d) (hs : BoxStep S) : BoxStep (move t S) := by
  classical
  obtain ⟨hb,T,he,g,hg⟩ := hs
  refine ⟨bounded_move t hb, move t T,?_,fun i => (g i).image (fun a => a + t i),?_⟩
  · filter_upwards [(measurePreserving_sub_right volume t).quasiMeasurePreserving.ae he]
      with x hx
    apply propext
    rw [mem_move,mem_move]
    exact iff_of_eq hx
  · intro x y h
    rw [mem_move,mem_move]
    apply hg
    intro i a ha
    rw [PiLp.sub_apply,PiLp.sub_apply,le_sub_iff_add_le,le_sub_iff_add_le]
    exact h i _ (Finset.mem_image_of_mem _ ha)

theorem boxStep_neg (hs : BoxStep S) : BoxStep (-S) := by
  classical
  obtain ⟨hb,T,he,g,hg⟩ := hs
  let R : Set (Space d) := {y | ∃ x ∈ T, ∀ i, ∀ a ∈ g i, a ≤ x i ↔ ¬ -a ≤ y i}
  refine ⟨hb.neg,R,?_,fun i => (g i).image Neg.neg,?_⟩
  · have hne : ∀ᵐ y : Space d ∂volume, ∀ i, ∀ a ∈ g i, y i ≠ -a := by
      rw [ae_all_iff]
      intro i
      rw [Filter.eventually_all_finset]
      exact fun _ _ => ae_coord_ne _ _
    filter_upwards [hne,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae he]
      with y hy hT
    have hc (i) (a) (ha : a ∈ g i) : a ≤ (-y) i ↔ ¬ -a ≤ y i := by
      rw [PiLp.neg_apply,le_neg,not_le,lt_iff_le_and_ne]
      exact ⟨fun h => ⟨h,hy i a ha⟩,And.left⟩
    change (-y ∈ S) = (y ∈ R)
    apply propext
    rw [show (-y ∈ S) ↔ (-y ∈ T) from iff_of_eq hT]
    refine ⟨fun h => ⟨_,h,hc⟩,?_⟩
    rintro ⟨x,hx,h⟩
    exact (hg x (-y) (fun i a ha => (h i a ha).trans (hc i a ha).symm)).mp hx
  · intro x y h
    have heq (i) (a) (ha : a ∈ g i) := h i _ (Finset.mem_image_of_mem Neg.neg ha)
    constructor
    · rintro ⟨z,hz,hxy⟩
      exact ⟨z,hz,fun i a ha => (hxy i a ha).trans (not_congr (heq i a ha))⟩
    · rintro ⟨z,hz,hyx⟩
      exact ⟨z,hz,fun i a ha => (hyx i a ha).trans (not_congr (heq i a ha).symm)⟩

/-- Count by a common finite list of candidate exponents. -/
theorem periodize_eq_sum (N : ℕ) (S : Set (Space d)) (y : Space d) (L : Finset (Index d))
    (h : fibre N S y ⊆ L) :
    periodize N S y = ∑ m ∈ L, S.indicator (fun _ => (1 : ℤ)) (y + scaled N m) := by
  classical
  have he : fibre N S y = (↑(L.filter fun m => y + scaled N m ∈ S) : Set (Index d)) := by
    ext m
    simp only [Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun hm => ⟨h hm,hm⟩,fun hh => hh.2⟩
  rw [periodize,he,Set.ncard_coe_finset]
  simp [Set.indicator,Finset.sum_boole]

/-- Every bounded rectangular step set gives zero in the periodic quotient. -/
theorem charge_boxStep (hN : 0 < N) (hs : BoxStep S) : charge N S = 0 := by
  classical
  obtain ⟨hb,T,he,g,hg⟩ := hs
  let L := (fibres_finite hN hb).toFinset
  let G := fun i : Fin d => L.biUnion fun m => (g i).image (fun a => a - scaled N m i)
  let f := fun y : Space d => ∑ m ∈ L, T.indicator (fun _ => (1 : ℤ)) (y + scaled N m)
  refine countClass_zero.mpr ⟨G,f,?_,?_⟩
  · intro x y hxy
    refine Finset.sum_congr rfl fun m hm => ?_
    have heq : x + scaled N m ∈ T ↔ y + scaled N m ∈ T := by
      apply hg
      intro i a ha
      rw [PiLp.add_apply,PiLp.add_apply,← sub_le_iff_le_add,← sub_le_iff_le_add]
      exact hxy i _ (Finset.mem_biUnion.mpr ⟨m,hm,Finset.mem_image_of_mem _ ha⟩)
    simp only [Set.indicator,heq]
  · filter_upwards [ae_restrict_mem (μ := volume) measurable_cube,
      ae_restrict_of_ae (ae_lattice N he)] with y hy hy'
    have hsub : fibre N S y ⊆ L := fun m hm =>
      (fibres_finite hN hb).mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨y,hy,hm⟩)
    rw [periodize_eq_sum N S y L hsub]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hiff : y + scaled N m ∈ S ↔ y + scaled N m ∈ T := iff_of_eq (hy' m)
    simp only [Set.indicator,hiff]

theorem tcharge_boxStep (hN : 0 < N) (t : Space d) (hs : BoxStep S) : tcharge N t S = 0 := by
  rw [tcharge,charge_boxStep hN (boxStep_move t hs),
    charge_boxStep hN (boxStep_neg (boxStep_move t hs)),add_zero]

end RieszBases.Construction
