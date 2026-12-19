module

public import RieszBases.Sufficiency.GraphSplit.Step

@[expose] public section

/-!
# Rational graph boxes and a small ordered remainder
-/
open Set MeasureTheory Filter
open scoped Pointwise

noncomputable section
namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Tile d}
    {δ ε : ℝ}

theorem split_axes (I : Finset (Fin d)) (hI : I.Nonempty)
    (h : T.Graph B) (hbase : ∀ i ∈ I, i ≠ h.k) (hδ : 0 < δ) (hε : 0 < ε) :
    Nonempty (SplitAt h I δ ε) := by
  classical
  induction I using Finset.strongInductionOn generalizing T δ ε with
  | _ I ih =>
    obtain ⟨i,hi⟩ := hI
    have hk := hbase i hi
    let J := I.erase i
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · have he : I = {i} := by rw [← Finset.insert_erase hi]; unfold J at hJ; rw [hJ]; rfl
      rw [he]
      exact h.one_split hk hδ hε
    have hp : 0 < δ/2 := by positivity
    obtain ⟨U⟩ := h.one_split hk hp hε
    obtain ⟨η,hη,ht⟩ := U.row.tolerance
    have hj : ∀ j ∈ J, j ≠ U.g.k := by
      intro j hj
      rw [U.k]
      exact hbase _ (Finset.mem_of_mem_erase hj)
    obtain ⟨V⟩ := ih J (Finset.erase_ssubset hi) hJ U.g hj hp (lt_min hε hη)
    have hnest := ht V.row (fun i => (lt_min_iff.mp (V.small i)).2)
    have hs (i j) := (U.apart i).sub Set.Subset.rfl (V.within j)
    let L := U.row.append V.row hnest hs
    refine ⟨⟨V.R,V.g,V.k.trans U.k,?_,V.main.trans U.main,L,?_,?_,?_,?_,?_⟩⟩
    · intro j hj he
      apply V.keep j (by rwa [U.k])
      by_cases hji : j = i
      · exact Or.inr (U.keep j hj (.inl (Finset.mem_singleton.mpr hji)))
      exact he.imp (fun h => Finset.mem_erase.mpr ⟨hji,h⟩)
        (fun h => U.keep j hj (.inr h))
    · exact U.row.append_all V.row hnest hs (fun t => t.carrier ⊆ T.carrier) U.within
        (fun i => (V.within i).trans U.main)
    · exact U.row.append_all V.row hnest hs (fun t => Metric.diam t.carrier < ε) U.small
        (fun i => (lt_min_iff.mp (V.small i)).1)
    · rw [show L.budget = _ from U.row.append_budget V.row hnest hs]
      linarith [U.budget,V.budget]
    · exact U.row.append_all V.row hnest hs (fun t => Separated t V.R)
        (fun i => (U.apart i).sub Set.Subset.rfl V.main) V.apart
    · intro N hN
      rw [U.cost N hN,V.cost N hN,show L.total N = _ from U.row.append_total V.row hnest hs N]
      abel

theorem graph_split (hd : 3 ≤ d) (h : T.Graph B) (hδ : 0 < δ) (hε : 0 < ε) :
    Nonempty (GraphSplit B T δ ε) := by
  have hp : h.base.Nonempty := Finset.card_pos.mp (by rw [h.card_base]; omega)
  obtain ⟨U⟩ := split_axes h.base hp h (fun i hi => (h.mem_base i).mp hi) hδ hε
  have hh (i : Fin d) (hi : i ≠ U.g.k) : U.R.Good i := by
    rw [U.k] at hi
    exact U.keep _ hi (.inl ((h.mem_base i).mpr hi))
  exact ⟨⟨U.row.n,U.R,U.row.Q,U.row.pos,⟨U.g,fun i hi => (hh i hi).1,
    fun i hi => (hh i hi).2⟩,U.main,U.within,U.small,U.budget,U.row.inside,U.row.hits,
    U.row.nested,U.row.separate,U.apart,U.cost⟩⟩

end RieszBases.Construction.Subdivision
