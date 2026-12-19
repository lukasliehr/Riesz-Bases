module

public import RieszBases.Sufficiency.Subdivision.Remainder
public import RieszBases.Sufficiency.Cuts.Boxes

@[expose] public section

/-!
# Cost of the subdivision of one parent box
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations Cuts

variable {N d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {M : ℝ} {x y : Space d}

private theorem cost_union {S V : Set (Space d)} (t : Space d) (hN : 0 < N)
    (hs : Bornology.IsBounded S) (hv : Bornology.IsBounded V)
    (h : ∀ᵐ x ∂volume, x ∈ S → x ∉ V) :
    changeCost N t (S ∪ V) = changeCost N t S + changeCost N t V := by
  rw [changeCost,changeCost,changeCost,tcharge_union hN _ hs hv h,
    tcharge_union hN _ hs hv h,add_sub_add_comm]

theorem ae_avoid {X : Tile d} {L : List (Tile d)}
    (h : ∀ Y ∈ L, Separated X Y) : ∀ᵐ x ∂volume, x ∈ X.carrier → x ∉ occupied L := by
  classical
  have he : ∀ᵐ x ∂volume, ∀ Y ∈ L.toFinset, x ∈ Y.carrier → x ∈ interior Y.carrier := by
    rw [eventually_all_finset]
    intro Y _
    filter_upwards [Y.ae_interior] with x hx h'
    exact hx.symm ▸ h'
  filter_upwards [X.ae_interior,he] with x hx he h₁ h₂
  obtain ⟨Y,hY,hy⟩ := h₂
  exact disjoint_left.mp (h Y hY) (hx.symm ▸ h₁) (he _ (List.mem_toFinset.mpr hY) hy)

theorem cost_occupied (t : Space d) (L : List (Tile d)) (hN : 0 < N)
    (hP : Bornology.IsBounded P)
    (h : L.Pairwise Separated) (hd : ∀ X ∈ L, X.delta = t) :
    changeCost N t (P ∩ occupied L) = (L.map (Tile.cost P N)).sum := by
  induction L with
  | nil =>
    have he : occupied ([] : List (Tile d)) = ∅ := by ext; simp [occupied]
    rw [he,inter_empty,changeCost_boxStep hN t boxStep_empty]; rfl
  | cons X L ih =>
    obtain ⟨hs,hL⟩ := List.pairwise_cons.mp h
    have hu : occupied (X::L) = X.carrier ∪ occupied L := by
      ext x
      simp only [occupied,mem_ofPred,List.mem_cons,mem_union]
      exact ⟨fun ⟨Y,hY,hy⟩ => hY.elim (fun h => Or.inl (h ▸ hy))
        (fun h => Or.inr ⟨_,h,hy⟩),fun h => h.elim (fun hx => ⟨_,Or.inl rfl,hx⟩)
          (fun ⟨Y,hY,hy⟩ => ⟨_,Or.inr hY,hy⟩)⟩
    have ht : ∀ᵐ x ∂volume, x ∈ P ∩ X.carrier → x ∉ P ∩ occupied L :=
      (ae_avoid hs).mono fun _ he h₁ h₂ => he h₁.2 h₂.2
    rw [hu,inter_union_distrib_left,cost_union t hN (hP.subset inter_subset_left)
      (hP.subset inter_subset_left) ht,ih hL (fun Y hY => hd _ (List.mem_cons_of_mem _ hY)),
      List.map_cons,List.sum_cons,Tile.cost,hd _ List.mem_cons_self]

theorem Stock.cost (q : Stock T M) (hc : q.Complete) (hN : 0 < N) :
    q.batch.total P N = T.toTile.cost P N := by
  have he : P ∩ occupied q.batch.all ⊆ T.body := by
    rintro x ⟨hx,X,hX,hy⟩
    exact ⟨hx,q.subset hX hy⟩
  have hr : T.body \ (P ∩ occupied q.batch.all) = q.rest := by
    ext x; simp only [rest,Parent.body,Set.mem_sdiff,mem_inter_iff]; tauto
  have hz := changeCost_boxStep hN T.delta (q.rest_boxStep hc)
  rw [← hr,changeCost,tcharge_sdiff hN T.delta T.compact.isBounded he,
    tcharge_sdiff hN 0 T.compact.isBounded he] at hz
  have ht := cost_occupied T.delta q.batch.all hN B.compact.isBounded q.valid.sep
    (fun _ hx => q.delta hx)
  change (q.batch.all.map (Tile.cost P N)).sum = changeCost N T.delta T.body
  rw [← ht,changeCost,changeCost]
  rw [sub_sub_sub_comm] at hz
  exact (sub_eq_zero.mp hz).symm

/-- The output of a single parent, including its nonempty low-dimensional list
whenever the parent meets at least one oblique wall. -/
theorem parent_batch (T : Parent B) (hd : 3 ≤ d) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ b : Batch d, b.Valid B ∧ b.Within r ∧ b.budget < δ ∧
      (∀ U ∈ b.all, U.carrier ⊆ T.carrier) ∧ (T.toTile.Hits B → b.low ≠ []) ∧
      ∀ N, 0 < N → b.total P N = T.toTile.cost P N := by
  obtain ⟨M,hM,hs⟩ := scale_exists T.planes
  obtain ⟨q,hq,hb,hc,hne,_⟩ := Parent.process hd hM hs hr _ T.all_family hδ
  refine ⟨q.batch,q.valid,hq,hb,fun U hU => q.subset hU,?_,
    fun _ hN => q.cost (q.complete_of_covers hc) hN⟩
  rintro ⟨n,hn,ho,x,hx,hpx,he⟩
  exact hne ⟨active T.planes x,(T.relevantSets_iff _).mpr
    ⟨⟨x,⟨hpx,hx⟩,rfl⟩,n,hn,ho,mem_active.mpr ⟨T.normal_mem hn,he⟩⟩⟩

end RieszBases.Construction.Subdivision
