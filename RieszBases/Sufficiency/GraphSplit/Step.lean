module

public import RieszBases.Sufficiency.GraphSplit.Exchange

@[expose] public section

/-!
# Attaching the two small remainder rows of a single interval exchange
-/
open Set MeasureTheory Filter
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section
namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {N d : ℕ} {P : Set (Space d)} {B : Normal P} {T U : Tile d}
    {i : Fin d} {δ ε : ℝ}

structure SplitAt (h : T.Graph B) (I : Finset (Fin d)) (δ ε : ℝ) where
  R : Tile d
  g : R.Graph B
  k : g.k = h.k
  keep : ∀ i, i ≠ h.k → (i ∈ I ∨ T.Good i) → R.Good i
  main : R.carrier ⊆ T.carrier
  row : Row B
  within : row.Within T
  small : row.Small ε
  budget : row.budget < δ
  apart : ∀ i, Separated (row.Q i) R
  cost : ∀ N, 0 < N → T.cost P N = R.cost P N + row.total N

namespace Tile.Graph
variable (h : T.Graph B)

theorem slice_mass (hi : i ≠ h.k) {a b : ℝ} (hab : a < b) (t : Space d) :
    (T.slice i a b hab t).area h.base =
      (b-a) * T.area (h.base.erase i) := by
  rw [area,← Finset.mul_prod_erase _ _ ((h.mem_base i).mpr hi)]
  congr 1
  · simp [width,slice]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hji := (Finset.mem_erase.mp hj).1
    simp [width,slice,hji]

theorem one_split (hi : i ≠ h.k) (hδ : 0 < δ) (hε : 0 < ε) :
    Nonempty (SplitAt h {i} δ ε) := by
  let A := T.area (h.base.erase i)
  let C := h.scale ^ (d-1)
  have hA : 0 < A := T.area_pos _
  have hC : 0 < C := pow_pos h.scale_pos _
  obtain ⟨l,w,hl,hw,hb,h₁,h₂,hlq,hwq⟩ :=
    widths (show 0 < (δ/2)/(C*A) by positivity) T i
  have ha : T.lo i < T.lo i+l := by linarith
  have hab : T.lo i+l < T.lo i+l+w := by linarith
  let R := h.block i (T.lo i) (T.lo i+l) ha w
  let V := h.block i (T.lo i+l) (T.lo i+l+w) hab (-l)
  let W := T.slice i (T.lo i+l+w) (T.hi i) hb T.delta
  have hr : R.carrier ⊆ T.carrier := T.slice_sub ha _ le_rfl (hab.trans hb).le
  have hv : V.carrier ⊆ T.carrier := T.slice_sub hab _ ha.le hb.le
  have hu : W.carrier ⊆ T.carrier := T.slice_sub hb _ (ha.trans hab).le le_rfl
  have hrv : Separated V R := Disjoint.symm (T.slice_sep ha hab le_rfl _ _)
  have hrw : Separated W R := Disjoint.symm (T.slice_sep ha hb hab.le _ _)
  have hvw : Separated V W := T.slice_sep hab hb le_rfl _ _
  let g := h.fragment hi le_rfl (hab.trans hb).le ha w
  let gv := h.fragment hi ha.le hb.le hab (-l)
  let gu := h.restrict hu (T.slice_full _ _ hi.symm)
  obtain ⟨r,rv,rε,rb,rc⟩ := gv.residual hε
  obtain ⟨η,hη,ht⟩ := r.tolerance
  obtain ⟨s,sw,sε,sb,sc⟩ := gu.residual (lt_min hε hη)
  have hn := ht s fun j => (lt_min_iff.mp (sε j)).2
  have hs (i j) := hvw.sub (rv i) (sw j)
  let L := r.append s hn hs
  have hcost (N) (hN : 0 < N) : T.cost P N = R.cost P N + L.total N := by
    rw [show L.total N = _ from r.append_total s hn hs N,rc N hN,sc N hN,← add_assoc]
    exact h.exchange_cost hN hi hl hw hb
  refine ⟨⟨R,g,rfl,?_,hr,L,?_,?_,?_,?_,hcost⟩⟩
  · intro j hj hj'
    unfold Good
    change (∃ q : ℚ, (T.slice i _ _ ha (h.slide i w)).hi j -
      (T.slice i _ _ ha (h.slide i w)).lo j = q) ∧ (∃ q : ℚ, h.slide i w j = q)
    rw [h.slide_coord i w hj]
    by_cases hji : j = i
    · subst j
      simpa [slice] using And.intro hlq hwq
    · simpa [slice,hji,Good] using
        (show T.Good j from hj'.resolve_left (by simpa using hji))
  · exact r.append_all s hn hs (fun t => t.carrier ⊆ T.carrier)
      (fun i => (rv i).trans hv) (fun i => (sw i).trans hu)
  · exact r.append_all s hn hs (fun t => Metric.diam t.carrier < ε)
      rε (fun i => (lt_min_iff.mp (sε i)).1)
  · have h₃ : C * V.area h.base < δ/2 := by
      have hh := (lt_div_iff₀ (mul_pos hC hA)).mp h₁
      unfold V block
      rw [h.slice_mass hi,add_sub_cancel_left]
      unfold A at hh
      linarith
    have h₄ : C * W.area h.base < δ/2 := by
      have hh := (lt_div_iff₀ (mul_pos hC hA)).mp h₂
      unfold W
      rw [h.slice_mass hi]
      unfold A at hh
      linarith
    have hr' : r.budget < δ/2 := rb.trans_lt h₃
    have hs' : s.budget < δ/2 := sb.trans_lt h₄
    rw [show L.budget = _ from r.append_budget s hn hs]
    linarith
  · exact r.append_all s hn hs (fun t => Separated t R)
      (fun i => hrv.sub (rv i) Set.Subset.rfl) (fun i => hrw.sub (sw i) Set.Subset.rfl)

end Tile.Graph
end RieszBases.Construction.Subdivision
