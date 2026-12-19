module

public import RieszBases.Sufficiency.GraphSplit.Height

@[expose] public section

/-!
# Thin bands about the graph
-/
open Set MeasureTheory Filter Topology
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section
namespace RieszBases.Construction.Subdivision.Tile.Graph

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T U : Tile d}
    (h : T.Graph B)

def subgraph (hsub : U.carrier ⊆ T.carrier)
    (hc : ∀ x ∈ U.carrier, h.height x ∈ Ioo (U.lo h.k) (U.hi h.k)) : U.Graph B where
  normal := h.normal
  mem := h.mem
  oblique := h.oblique
  k := h.k
  nz := h.nz
  strict x hx := h.strict x (hsub hx)
  crosses x hx := ⟨_,hc x hx,h.point_inner x⟩

def restrict (hsub : U.carrier ⊆ T.carrier)
    (he : U.lo h.k = T.lo h.k ∧ U.hi h.k = T.hi h.k) : U.Graph B :=
  h.subgraph hsub fun _ hx => by rw [he.1,he.2]; exact h.height_mem (hsub hx)

include h in
theorem hits : T.Hits B := by
  refine ⟨h.normal,h.mem,h.oblique,h.point T.mid,h.point_mem T.mid_mem,?_,h.point_inner _⟩
  exact (h.mem_P (h.point_mem T.mid_mem)).mpr (h.point_inner _).le

theorem inward {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, |t| < r ∧ t * h.normal h.k < 0 := by
  rcases h.nz.lt_or_gt with hh | hh
  · exact ⟨r/2, by rw [abs_of_pos (by positivity)]; linarith,
      mul_neg_of_pos_of_neg (by positivity) hh⟩
  · exact ⟨-(r/2), by rw [abs_neg,abs_of_pos (by positivity)]; linarith,
      mul_neg_of_neg_of_pos (by linarith) hh⟩

include h in
theorem inside : (interior (P ∩ T.carrier)).Nonempty := by
  have hm := h.height_mem T.mid_mem
  obtain ⟨t,ht,hn⟩ := h.inward (lt_min (sub_pos.mpr hm.1) (sub_pos.mpr hm.2))
  let x := h.point T.mid + t • dir h.k
  have hx : x ∈ interior T.carrier := by
    rw [T.interior_iff]
    intro i
    by_cases hi : i = h.k
    · subst i
      have hh := abs_lt.mp ht
      simp only [x,PiLp.add_apply,h.point_coord,PiLp.smul_apply,smul_eq_mul]
      simp [dir]
      constructor <;> linarith [(lt_min_iff.mp ht).1,(lt_min_iff.mp ht).2,
        neg_abs_le t,le_abs_self t]
    · simpa [x,dir,hi,h.point_other _ hi] using (T.interior_iff _).mp T.mid_interior i
  rw [interior_inter]
  exact ⟨x,h.interior_P (interior_subset hx) (by
    unfold x
    rw [inner_add_right,h.point_inner,real_inner_smul_right,inner_dir]
    linarith),hx⟩

def band (r : ℝ) (hr : 0 < r) : Tile d where
  lo i := if i = h.k then h.height T.mid - r else T.lo i
  hi i := if i = h.k then h.height T.mid + r else T.hi i
  lt i := by
    by_cases hi : i = h.k
    · simp [hi]; linarith
    · simpa [hi] using T.lt i
  delta := T.delta

theorem band_sub {r : ℝ} (hr : 0 < r)
    (hm : T.lo h.k + r ≤ h.height T.mid ∧ h.height T.mid + r ≤ T.hi h.k) :
    (h.band r hr).carrier ⊆ T.carrier := by
  refine Tile.sub_of_bounds fun i => ?_
  by_cases hi : i = h.k
  · simp [hi,band]; constructor <;> linarith
  · simp [band,hi]

theorem band_slope {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hw : ∀ i, i ≠ h.k → T.width i ≤ 2*ρ)
    (hk : h.slope * ρ < r) (x : Space d) (hx : x ∈ (h.band r hr).carrier) :
    h.height x ∈ Ioo ((h.band r hr).lo h.k) ((h.band r hr).hi h.k) := by
  have hu : |h.height x - h.height T.mid| ≤ h.slope * ρ := by
    refine h.slope_bound hρ.le fun i hi => ?_
    have he := hx i
    simp [band,hi] at he
    rw [abs_le]
    constructor <;> linarith [(T.width_half i).1,(T.width_half i).2,hw i hi]
  simp [band]
  constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]

theorem band_diam {r ρ : ℝ} (hr : 0 < r) (_hρ : 0 < ρ)
    (hw : ∀ i, i ≠ h.k → T.width i ≤ 2*ρ) (hk : ρ ≤ r) :
    Metric.diam (h.band r hr).carrier ≤ (d+1 : ℝ) * (r+r) := by
  refine Tile.diam_bound _ (p := h.point T.mid) hr.le fun x hx i => ?_
  have he := hx i
  by_cases hi : i = h.k
  · subst i
    rw [h.point_coord,abs_le]
    simp [band] at he
    constructor <;> linarith
  · rw [h.point_other _ hi,abs_le]
    simp [band,hi] at he
    constructor <;> linarith [(T.width_half i).1,(T.width_half i).2,hw i hi]

end RieszBases.Construction.Subdivision.Tile.Graph
