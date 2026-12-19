module

public import RieszBases.Sufficiency.Subdivision.Combine
public import RieszBases.Sufficiency.Subdivision.Refine

@[expose] public section

/-!
# Proposition 6.2

Assemble the subdivisions in nesting order and perform the rational
rearrangement of each graph piece. The total estimate and counting
identity hold simultaneously for the two resulting lists.
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace Pointwise

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P}

namespace Batch

private theorem sum_get {α : Type*} [AddCommMonoid α] (L : List (Tile d)) (f : Tile d → α) :
    ∑ i, f (L.get i) = (L.map f).sum := by
  have he := congrArg (fun l : List (Tile d) => (l.map f).sum) (List.ofFn_get L)
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def] using he

private theorem pair_get {L : List (Tile d)} (h : L.Pairwise Separated)
    (i j : Fin L.length) (hne : i ≠ j) : Separated (L.get i) (L.get j) := by
  have h' : (List.ofFn L.get).Pairwise Separated := by rwa [List.ofFn_get]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact List.pairwise_ofFn.mp h' hlt
  exact (List.pairwise_ofFn.mp h' hlt).symm

theorem to_decomposition {q : Batch d} (hq : q.Valid B) (hr : q.Rational B)
    (hs : q.Symmetric) (hn : q.low ≠ []) {δ : ℝ} (hb : q.budget < δ)
    (hc : ∀ N, 0 < N → charge N P + q.total P N = 0) : Nonempty (Decomposition B δ) := by
  classical
  have hm (i : Fin q.low.length ⊕ Fin q.high.length) :
      Sum.elim q.low.get q.high.get i ∈ q.all := by
    cases i with
    | inl i => exact List.mem_append_left _ (List.get_mem _ _)
    | inr i => exact List.mem_append_right _ (List.get_mem _ _)
  refine ⟨{
    q := q.low.length
    g := q.high.length
    Q := q.low.get
    G := q.high.get
    pos := List.length_pos_iff.mpr hn
    budget := (sum_get _ _).trans_lt hb
    inside := fun i => hq.inside _ (List.get_mem _ _)
    hits := fun i => hq.hits _ (List.get_mem _ _)
    nested := ?_
    graph := fun j => (hr _ (List.get_mem _ _)).some
    separate := ?_
    reflected := fun i j => hs _ (hm i) _ (hm j)
    cost := ?_ }⟩
  · intro i j hij
    have hh : (List.ofFn q.low.get).IsChain (Tile.Nests P) := by rw [List.ofFn_get]; exact hq.chain
    have hj : i.val + 1 < q.low.length := hij.symm ▸ j.isLt
    have he : (⟨i.val + 1,hj⟩ : Fin q.low.length) = j := Fin.ext hij
    rw [← he]
    exact List.isChain_ofFn.mp hh i.val hj
  · intro i j hij
    obtain ⟨hl,hh,hc⟩ := List.pairwise_append.mp hq.sep
    cases i with
    | inl i =>
      cases j with
      | inl j => exact pair_get hl i j (fun h => hij (congrArg Sum.inl h))
      | inr j => exact hc _ (List.get_mem _ i) _ (List.get_mem _ j)
    | inr i =>
      cases j with
      | inl j => exact (hc _ (List.get_mem _ j) _ (List.get_mem _ i)).symm
      | inr j => exact pair_get hh i j (fun h => hij (congrArg Sum.inr h))
  · intro N hN
    rw [sum_get q.low (Tile.cost P N),sum_get q.high (Tile.cost P N),add_assoc]
    simpa only [total,all,List.map_append,List.sum_append] using hc N hN

end Batch

/-- Subdivide the paired family into a small nested list and rational
graph boxes, preserving the periodic counting equation for every N. -/
theorem exists_decomposition (hd : 3 ≤ d) (B : Normal P) (ho : ∃ n ∈ B.D, Oblique n)
    (h : Families P) {δ : ℝ} (hδ : 0 < δ) : Nonempty (Decomposition B δ) := by
  obtain ⟨q,hq,hb,hn,hs,hc⟩ := h.combine B hd ho (half_pos hδ)
  obtain ⟨b,hv,hr,hs',hn',hb',hc'⟩ := Batch.rationalize hd hq hn hs (half_pos hδ)
  refine Batch.to_decomposition hv hr hs' hn' (by linarith) fun N hN => ?_
  rw [hc' N hN]
  exact hc N hN

end RieszBases.Construction.Subdivision
