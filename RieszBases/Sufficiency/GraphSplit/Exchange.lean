module

public import RieszBases.Sufficiency.GraphSplit.Slice
public import RieszBases.Sufficiency.GraphSplit.Residual

@[expose] public section

/-!
# An interval exchange rationalizing one base coordinate
-/
open Set MeasureTheory Filter
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section
namespace RieszBases.Construction.Subdivision.Tile

open Criterion Relations

variable {N d : ℕ} {P : Set (Space d)} {B : Normal P} {T U : Tile d}
    {i : Fin d} {a b c : ℝ}

def Good (T : Tile d) (i : Fin d) : Prop :=
  (∃ q : ℚ, T.hi i - T.lo i = q) ∧ (∃ q : ℚ, T.delta i = q)

namespace Graph

variable (h : T.Graph B)

def block (i : Fin d) (a b : ℝ) (hab : a < b) (t : ℝ) :=
  T.slice i a b hab (h.slide i t)

def fragment (hi : i ≠ h.k) (ha : T.lo i ≤ a) (hb : b ≤ T.hi i)
    (hab : a < b) (t : ℝ) : (h.block i a b hab t).Graph B :=
  h.restrict (T.slice_sub hab _ ha hb) (T.slice_full _ _ hi.symm)

theorem shift_charge (hN : 0 < N) (hi : i ≠ h.k) (ha : T.lo i ≤ a) (hb : b ≤ T.hi i)
    (hab : a < b) (w : ℝ)
    (ha' : T.lo i ≤ a+w) (hb' : b+w ≤ T.hi i) :
    tcharge N (h.slide i w) (P ∩ (h.block i a b hab w).carrier) =
      tcharge N T.delta (P ∩ (T.slice i (a+w) (b+w) (by linarith) T.delta).carrier) := by
  let g := h.fragment hi ha hb hab w
  let g' := h.restrict (T.slice_sub (by linarith : a+w < b+w) T.delta ha' hb')
    (T.slice_full _ _ hi.symm)
  refine g.tcharge_eq g' hN _ _ rfl rfl (h.slide_inner _ _) ?_
  intro j hj
  rw [h.slide_coord i w (show j ≠ h.k from hj)]
  by_cases he : j = i
  · simp [he,block,slice]; constructor <;> ring
  · simp [he,block,slice]

theorem exchange_cost (hN : 0 < N) (hi : i ≠ h.k)
    {l w : ℝ} (hl : 0 < l) (hw : 0 < w) (hs : T.lo i + l + w < T.hi i) :
    T.cost P N =
      (h.block i (T.lo i) (T.lo i+l) (by linarith) w).cost P N +
      (h.block i (T.lo i+l) (T.lo i+l+w) (by linarith) (-l)).cost P N +
      (T.slice i (T.lo i+l+w) (T.hi i) hs T.delta).cost P N := by
  have h₁ := h.shift_charge hN hi (le_refl (T.lo i)) (by linarith : T.lo i+l ≤ T.hi i)
    (by linarith) w (by linarith) hs.le
  have h₂ := h.shift_charge hN hi (by linarith : T.lo i ≤ T.lo i+l) hs.le
    (by linarith) (-l) (by linarith) (by linarith)
  have he : T.lo i + l + -l = T.lo i := by ring
  have he' : T.lo i + l + w + -l = T.lo i + w := by ring
  simp only [he,he'] at h₂
  have ht := T.slice_three hN P (by linarith : T.lo i < T.lo i+w)
    (by linarith : T.lo i+w < T.lo i+l+w) hs T.delta T.delta T.delta T.delta
  have hb := T.slice_three hN P (by linarith : T.lo i < T.lo i+l)
    (by linarith : T.lo i+l < T.lo i+l+w) hs (h.slide i w) (h.slide i (-l)) T.delta 0
  unfold cost changeCost
  rw [ht,hb]
  unfold block at h₁ h₂ ⊢
  simp only [slice] at h₁ h₂ ⊢
  rw [h₁,h₂]
  abel

theorem widths {ρ : ℝ} (hρ : 0 < ρ) (T : Tile d) (i : Fin d) :
    ∃ (l w : ℝ), 0 < l ∧ 0 < w ∧ T.lo i+l+w < T.hi i ∧
      w < ρ ∧ T.hi i - (T.lo i+l+w) < ρ ∧
      (∃ q : ℚ, l = q) ∧ (∃ q : ℚ, T.delta i + w = q) := by
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn
    (max_lt (T.width_pos i) (sub_lt_self (T.width i) hρ))
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn
    (show T.delta i < T.delta i + (T.width i - l) by linarith)
  obtain ⟨hp,hq⟩ := max_lt_iff.mp hl
  unfold width at hl' hv' hq
  exact ⟨l,v-T.delta i,hp,by linarith,by linarith,by linarith,by linarith,
    ⟨l,rfl⟩,⟨v,by ring⟩⟩

end Graph
end RieszBases.Construction.Subdivision.Tile
