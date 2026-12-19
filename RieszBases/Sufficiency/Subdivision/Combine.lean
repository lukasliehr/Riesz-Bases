module

public import RieszBases.Sufficiency.Subdivision.Cost

@[expose] public section

/-!
# Combining the parent subdivisions

A single oblique wall guarantees a nonempty first list even if some of
the original parent boxes do not meet an oblique wall. Reflection
preserves the incidence with the union of the oblique walls.
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace Pointwise

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P}

namespace Families

variable (f : Families P)

theorem some_hit (h : ∃ n ∈ B.D, Oblique n) : ∃ i, (f.tile i).Hits B := by
  obtain ⟨n,hn,ho⟩ := h
  obtain ⟨x,hx,hx'⟩ := B.clean n hn
  have hp : x ∈ P := (B.mem _).mpr fun v hv => by
    rcases eq_or_ne v n with rfl | h
    · exact hx.le
    exact (hx' v hv h).le
  obtain ⟨i,hi⟩ := f.cover x hp
  rcases hi with hi | hi
  · exact ⟨i,n,hn,ho,x,hi,hp,hx⟩
  have hno : Oblique (-n) := by
    intro k
    exact ⟨fun h => (ho k).2 (by rw [← h,neg_neg]),fun h => (ho k).1 (neg_injective h)⟩
  exact ⟨i,-n,B.neg _ hn,hno,-x,hi,B.sym _ hp,by rw [inner_neg_left,inner_neg_right,neg_neg,hx]⟩

theorem on_subset (B : Normal P) (hd : 3 ≤ d) (s : Finset (Fin f.n))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : Batch d, b.Valid B ∧ b.budget < δ ∧
      (∀ U ∈ b.all, ∃ i ∈ s, U.carrier ⊆ (f.tile i).carrier) ∧
      (∀ i ∈ s, (f.tile i).Hits B → b.low ≠ []) ∧
      ∀ N, 0 < N → b.total P N = ∑ i ∈ s, (f.tile i).cost P N := by
  classical
  induction s using Finset.induction_on generalizing δ with
  | empty =>
    exact ⟨Batch.empty d,Batch.empty_valid B,by simpa [Batch.empty,Batch.budget] using hδ,
      by simp [Batch.empty,Batch.all],by simp,by simp [Batch.empty,Batch.all,Batch.total]⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb,hbδ,hsub,hne,hcost⟩ := ih (half_pos hδ)
    obtain ⟨r,hr,_,hcap⟩ := hb.cap zero_lt_one
    let T : Parent B := ⟨f.tile i,f.inside i⟩
    obtain ⟨w,hw,hwr,hwδ,hwsub,hwne,hwcost⟩ := parent_batch T hd hr (half_pos hδ)
    have hsep : b.Apart w := by
      intro U hU V hV
      obtain ⟨j,hj,h⟩ := hsub U hU
      have hji : j ≠ i := by rintro rfl; exact hi hj
      exact Separated.sub (f.separate j i hji) h (hwsub _ hV)
    have hh := hb.append hw hsep (fun V hV => hcap _ (hwr _ (List.mem_append_left _ hV)))
    refine ⟨b.append w,hh,?_,?_,?_,?_⟩
    · rw [Batch.budget_append]; linarith
    · intro U hU
      rcases Batch.mem_append.mp hU with h | h
      · obtain ⟨j,hj,hj'⟩ := hsub U h
        exact ⟨j,Finset.mem_insert_of_mem hj,hj'⟩
      exact ⟨i,Finset.mem_insert_self _ _,hwsub _ h⟩
    · intro j hj h he
      obtain ⟨hb₀,hw₀⟩ := List.append_eq_nil_iff.mp he
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hwne h hw₀
      exact hne _ hj h hb₀
    · intro N hN
      rw [Batch.total_append,Finset.sum_insert hi,hcost N hN,hwcost N hN,add_comm]


include f in
theorem combine (B : Normal P) (hd : 3 ≤ d) (ho : ∃ n ∈ B.D, Oblique n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : Batch d, b.Valid B ∧ b.budget < δ ∧ b.low ≠ [] ∧ b.Symmetric ∧
      ∀ N, 0 < N → charge N P + b.total P N = 0 := by
  obtain ⟨b,hb,hbδ,hsub,hne,hc⟩ := f.on_subset B hd Finset.univ hδ
  obtain ⟨i,hi⟩ := f.some_hit ho
  refine ⟨b,hb,hbδ,hne i (Finset.mem_univ _) hi,?_,fun N hN => ?_⟩
  · intro U hu V hv
    obtain ⟨j,_,hj⟩ := hsub _ hu
    obtain ⟨k,_,hk⟩ := hsub _ hv
    exact (f.reflected j k).mono (interior_mono hj) (interior_mono (fun x hx => @hk (-x) hx))
  · rw [hc _ hN]; exact f.cost _ hN

end Families

end RieszBases.Construction.Subdivision
