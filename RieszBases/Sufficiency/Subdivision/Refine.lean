module

public import RieszBases.Sufficiency.Subdivision.Batch
public import RieszBases.Sufficiency.GraphSplit.Result

@[expose] public section

/-!
# Appending the thin graph bands

A graph split can be made with every exceptional box as small as needed
by the preceding row. We preserve the low-dimensional tiles and replace
each graph tile by one rational graph and a finite row of small bands.
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace Pointwise

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P}

namespace GraphSplit

variable {T : Tile d} {δ ε : ℝ} (g : GraphSplit B T δ ε)

def batch : Batch d := ⟨List.ofFn g.Q,[g.R]⟩

theorem batch_valid : g.batch.Valid B := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine List.pairwise_append.mpr ⟨List.pairwise_ofFn.mpr ?_,by simp [batch],?_⟩
    · exact fun _ _ h => g.separate _ _ h.ne
    intro X hx Y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain rfl : Y = g.R := List.mem_singleton.mp hy
    exact g.apart i
  · intro X hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact g.inside i
  · intro X hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact g.hits i
  · exact List.isChain_ofFn.mpr fun i hi => g.nested _ _ rfl
  · intro X hx
    obtain rfl : X = g.R := List.mem_singleton.mp hx
    exact ⟨g.graph.toGraph⟩

theorem batch_budget : g.batch.budget < δ := by
  simpa only [Batch.budget,batch,List.map_ofFn,List.sum_ofFn,Function.comp_def] using g.budget

theorem batch_total (N : ℕ) (hN : 0 < N) : g.batch.total P N = T.cost P N := by
  rw [g.cost N hN]
  simp only [Batch.total,batch,Batch.all,List.map_append,List.map_ofFn,List.sum_ofFn,
    List.map_singleton,List.sum_append,List.sum_singleton,Function.comp_def]
  exact add_comm _ _

theorem batch_sub (X : Tile d) (hx : X ∈ g.batch.all) : X.carrier ⊆ T.carrier := by
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact g.within i
  obtain rfl : X = g.R := List.mem_singleton.mp h
  exact g.sub

theorem batch_small (X : Tile d) (hx : X ∈ g.batch.low) : diam X.carrier < ε := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact g.small i

end GraphSplit

namespace Batch

def Rational (B : Normal P) (b : Batch d) : Prop := ∀ U ∈ b.high, Nonempty (U.RationalGraph B)

def Below (L : List (Tile d)) (b : Batch d) : Prop :=
  ∀ U ∈ b.all, ∃ V ∈ L, U.carrier ⊆ V.carrier

theorem graph_batch (B : Normal P) (hd : 3 ≤ d) (L : List (Tile d))
    (h : L.Pairwise Separated) (hg : ∀ U ∈ L, Nonempty (U.Graph B))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ b : Batch d, b.Valid B ∧ b.Rational B ∧ b.Below L ∧ b.budget < δ ∧
      (∀ U ∈ b.low, diam U.carrier < ε) ∧
      ∀ N, 0 < N → b.total P N = (L.map (Tile.cost P N)).sum := by
  induction L generalizing δ ε with
  | nil =>
    refine ⟨empty d,empty_valid B,?_,?_,?_,?_,?_⟩ <;>
      simp [empty,Rational,Below,all,budget,total,hδ]
  | cons T L ih =>
    obtain ⟨hs,hl⟩ := List.pairwise_cons.mp h
    obtain ⟨hT⟩ := hg T List.mem_cons_self
    obtain ⟨g⟩ := graph_split hd hT (half_pos hδ) hε
    obtain ⟨r,hr,hle,hcap⟩ := g.batch_valid.cap hε
    obtain ⟨b,hb,hbq,hbsub,hbδ,hbr,hbc⟩ := ih hl
      (fun X hX => hg _ (List.mem_cons_of_mem _ hX)) (half_pos hδ) hr
    have hsep : g.batch.Apart b := by
      intro X hx Y hy
      obtain ⟨V,hV,hv⟩ := hbsub _ hy
      exact (hs V hV).sub (g.batch_sub _ hx) hv
    have hv := g.batch_valid.append hb hsep (fun X hx => hcap X (hbr X hx))
    refine ⟨g.batch.append b,hv,?_,?_,?_,?_,?_⟩
    · intro X hx
      rcases List.mem_append.mp hx with h | h
      · obtain rfl : X = g.R := List.mem_singleton.mp h
        exact ⟨g.graph⟩
      exact hbq _ h
    · intro X hx
      rcases mem_append.mp hx with h | h
      · exact ⟨T,List.mem_cons_self,g.batch_sub _ h⟩
      obtain ⟨V,hV,hv⟩ := hbsub X h
      exact ⟨V,List.mem_cons_of_mem _ hV,hv⟩
    · rw [budget_append]; linarith [g.batch_budget]
    · intro X hx
      exact (List.mem_append.mp hx).elim (g.batch_small X) (fun h => (hbr X h).trans_le hle)
    · intro N hN
      rw [total_append,g.batch_total N hN,hbc N hN,List.map_cons,List.sum_cons]

variable {q : Batch d}

theorem rationalize (hd : 3 ≤ d) (hq : q.Valid B) (hp : q.low ≠ []) (hs : q.Symmetric)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : Batch d, b.Valid B ∧ b.Rational B ∧ b.Symmetric ∧ b.low ≠ [] ∧
      b.budget < q.budget + δ ∧ ∀ N, 0 < N → b.total P N = q.total P N := by
  let a : Batch d := ⟨q.low,[]⟩
  obtain ⟨hl,hh,hc⟩ := List.pairwise_append.mp hq.sep
  have ha : a.Valid B := ⟨by simpa [all,a] using hl,hq.inside,hq.hits,hq.chain,by simp [a]⟩
  obtain ⟨r,hr,_,hcap⟩ := ha.cap zero_lt_one
  obtain ⟨w,hw,hwq,hsub,hb,hsize,hcost⟩ := graph_batch B hd q.high hh hq.graph hδ hr
  have hs₀ : a.Apart w := by
    intro X hx Y hy
    obtain ⟨V,hV,hv⟩ := hsub _ hy
    have hx' : X ∈ q.low := by simpa [a,all] using hx
    exact (hc X hx' V hV).sub Subset.rfl hv
  have hu : (a.append w).Below q.all := by
    intro X hx
    rcases mem_append.mp hx with h | h
    · exact ⟨X,List.mem_append_left _ (by simpa [a,all] using h),Subset.rfl⟩
    obtain ⟨V,hV,hv⟩ := hsub _ h
    exact ⟨V,List.mem_append_right _ hV,hv⟩
  refine ⟨a.append w,ha.append hw hs₀ (fun X hx => hcap X (hsize X hx)),?_,?_,?_,?_,?_⟩
  · simpa only [Rational,append,a,List.nil_append] using hwq
  · intro X hx Y hy
    obtain ⟨V,hV,hv⟩ := hu X hx
    obtain ⟨W,hW,hw⟩ := hu Y hy
    exact (hs V hV W hW).mono (interior_mono hv) (interior_mono (fun x hx => @hw (-x) hx))
  · exact fun h => hp (List.append_eq_nil_iff.mp h).1
  · rw [budget_append]
    exact add_lt_add_right hb _
  · intro N hN
    rw [total_append,hcost N hN]
    simp [total,all,a]

end Batch

end RieszBases.Construction.Subdivision
