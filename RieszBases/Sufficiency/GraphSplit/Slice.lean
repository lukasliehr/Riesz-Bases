module

public import RieszBases.Sufficiency.GraphSplit.Cost
public import RieszBases.Sufficiency.GraphSplit.Band

@[expose] public section

/-!
# Tangential slices and balanced displacements
-/
open Set MeasureTheory Filter
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section
namespace RieszBases.Construction.Subdivision.Tile

open Criterion Relations

variable {N d : ℕ} {P : Set (Space d)} {B : Normal P} {T U : Tile d}
    {i : Fin d} {a b c : ℝ}

def slice (T : Tile d) (i : Fin d) (a b : ℝ) (h : a < b) (t : Space d) : Tile d where
  lo := Function.update T.lo i a
  hi := Function.update T.hi i b
  lt j := by
    by_cases hj : j = i
    · simpa [hj] using h
    · simpa [hj] using T.lt j
  delta := t

theorem slice_sub (T : Tile d) (h : a < b) (t : Space d)
    (hl : T.lo i ≤ a) (hu : b ≤ T.hi i) :
    (T.slice i a b h t).carrier ⊆ T.carrier := by
  refine sub_of_bounds fun k => ?_
  by_cases hk : k = i
  · simpa [slice,hk] using And.intro hl hu
  · simp [slice,hk]

theorem slice_full (T : Tile d) (h : a < b) (t : Space d) {j : Fin d} (hj : j ≠ i) :
    (T.slice i a b h t).lo j = T.lo j ∧ (T.slice i a b h t).hi j = T.hi j := by
  simp [slice,hj]

theorem slice_sep (T : Tile d) (h : a < b) {c e : ℝ} (h' : c < e) (hbc : b ≤ c)
    (t u : Space d) : Separated (T.slice i a b h t) (T.slice i c e h' u) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have h₁ := ((T.slice i a b h t).interior_iff _ |>.mp hx i).2
  have h₂ := ((T.slice i c e h' u).interior_iff _ |>.mp hy i).1
  simp [slice] at h₁ h₂
  linarith

theorem slice_partition (hN : 0 < N) (T : Tile d) (P : Set (Space d))
    (h : a < b) (h' : b < c) (t u w v : Space d) :
    tcharge N v (P ∩ (T.slice i a c (h.trans h') t).carrier) =
      tcharge N v (P ∩ (T.slice i a b h u).carrier) +
      tcharge N v (P ∩ (T.slice i b c h' w).carrier) := by
  have he : (T.slice i a c (h.trans h') t).carrier =
      (T.slice i a b h u).carrier ∪ (T.slice i b c h' w).carrier := by
    ext x
    constructor
    · intro hx
      rcases le_total (x i) b with hl | hl
      · left
        intro j
        by_cases hj : j = i
        · exact ⟨(hx j).1,by simpa [slice,hj] using hl⟩
        · simpa [slice,hj] using hx j
      · right
        intro j
        by_cases hj : j = i
        · exact ⟨by simpa [slice,hj] using hl,(hx j).2⟩
        · simpa [slice,hj] using hx j
    · rintro (hx|hx) j
      · by_cases hj : j = i
        · have hh := hx j
          simp [slice,hj] at hh ⊢
          exact ⟨hh.1,hh.2.trans h'.le⟩
        · simpa [slice,hj] using hx j
      · by_cases hj : j = i
        · have hh := hx j
          simp [slice,hj] at hh ⊢
          exact ⟨h.le.trans hh.1,hh.2⟩
        · simpa [slice,hj] using hx j
  rw [he,Set.inter_union_distrib_left]
  refine tcharge_union hN _ ((T.slice i a b h u).bounded.subset Set.inter_subset_right)
    ((T.slice i b c h' w).bounded.subset Set.inter_subset_right) ?_
  filter_upwards [ae_coord_ne i b] with x hx h₁ h₂
  have h₃ := (h₁.2 i).2
  have h₄ := (h₂.2 i).1
  simp [slice] at h₃ h₄
  exact hx (le_antisymm h₃ h₄)

theorem slice_three (hN : 0 < N) (T : Tile d) (P : Set (Space d))
    (h : T.lo i < a) (h' : a < b) (h'' : b < T.hi i) (t u w v : Space d) :
    tcharge N v (P ∩ T.carrier) =
      (tcharge N v (P ∩ (T.slice i (T.lo i) a h t).carrier) +
      tcharge N v (P ∩ (T.slice i a b h' u).carrier)) +
      tcharge N v (P ∩ (T.slice i b (T.hi i) h'' w).carrier) := by
  rw [← slice_partition (i := i) hN T P h h' T.delta,
    ← slice_partition (i := i) hN T P (h.trans h') h'' T.delta]
  simp [carrier,slice]

namespace Graph
variable (h : T.Graph B)

def slide (i : Fin d) (t : ℝ) :=
  T.delta + t • dir i - (t * h.normal i / h.normal h.k) • dir h.k

theorem slide_inner (i : Fin d) (t : ℝ) : ⟪h.normal,h.slide i t⟫ = ⟪h.normal,T.delta⟫ := by
  rw [slide,inner_sub_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,inner_dir,inner_dir,div_mul_cancel₀ _ h.nz,add_sub_cancel_right]

theorem slide_coord (i : Fin d) (t : ℝ) {j : Fin d} (hj : j ≠ h.k) :
    h.slide i t j = T.delta j + if j = i then t else 0 := by
  by_cases he : j = i <;> simp [slide,dir,he,hj]; grind

end Graph
end RieszBases.Construction.Subdivision.Tile
