module

public import RieszBases.Sufficiency.Geometry.Refine

@[expose] public section

/-!
# Assembling translated cells

One row corresponds to a retained translate of one cell of one packet.
Removing the previous packets gives pairwise disjoint open boxes, both
before and after reflection.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace RieszBases.Construction

open Criterion

variable {d n N : ℕ} {P : Set (Space d)} {B : Normal P}

namespace Packet

structure Assembly (B : Normal P) (n : ℕ) where
  A : Fin n → Packet B
  R : ∀ i, Refinement A i
  covers : ∀ x ∈ P, ∃ i, x ∈ (A i).region

theorem assembly_exists (B : Normal P) (k : Fin d) : ∃ n, Nonempty (Assembly B n) := by
  obtain ⟨n,A,hA⟩ := finite_cover B k
  exact ⟨n,⟨⟨A,fun i => Classical.choice (refine_exists A i),hA⟩⟩⟩

namespace Assembly

variable (L : Assembly B n)

abbrev Row := Σ i : Fin n, Σ Q : (L.R i).cells, ↥((L.R i).retained Q.val)

def brick (i : L.Row) := i.2.1.val.translate i.2.2.val

def offset (i : L.Row) := -i.2.2.val

theorem region {z : Space d} {i : L.Row} (h : z ∈ (L.brick i).core) :
    z ∈ (L.A i.1).region :=
  (L.R i.1).mem_region i.2.1.property i.2.2.property h

theorem not_old {z : Space d} {i : L.Row} (h : z ∈ (L.brick i).core) :
    z ∉ old L.A i.1 := by
  exact Set.disjoint_left.mp (((L.R i.1).mem_retained.mp i.2.2.property).2) h

theorem separate (i j : L.Row) (hne : i ≠ j) :
    Disjoint (L.brick i).core (L.brick j).core := by
  apply Set.disjoint_left.mpr
  intro z hi hj
  have he : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact (L.not_old hj ⟨_,h,L.region hi⟩).elim
    · exact h
    · exact (L.not_old hi ⟨_,h,L.region hj⟩).elim
  obtain ⟨i,Q,t⟩ := i
  obtain ⟨j,W,s⟩ := j
  change i = j at he
  subst j
  have h₁ := (L.R i).core_sub Q.property _ hi
  have h₂ := (L.R i).core_sub W.property _ hj
  have ht := ((L.R i).mem_retained.mp t.property).1
  have hs := ((L.R i).mem_retained.mp s.property).1
  have hts : t.val = s.val := by
    by_contra hn
    exact Set.disjoint_left.mp ((L.A i).disjoint _ ht _ hs hn) h₁ h₂
  change z ∈ (Q.val.translate t.val).core at hi
  change z ∈ (W.val.translate s.val).core at hj
  rw [Brick.core_translate,mem_move] at hi hj
  rw [← hts] at hj
  have hQ : Q = W := Subtype.ext ((L.R i).unique _ Q.property _ W.property _ hi hj)
  subst W
  exact hne (by rw [show t = s from Subtype.ext hts])

theorem reflected (i j : L.Row) :
    Disjoint (L.brick i).core (-(L.brick j).core) := by
  apply Set.disjoint_left.mpr
  intro z hi hj
  change -z ∈ (L.brick j).core at hj
  have he : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact (L.not_old hj ⟨_,h,(L.A _).symm (L.region hi)⟩).elim
    · exact h
    · exact (L.not_old hi ⟨_,h,by simpa using (L.A _).symm (L.region hj)⟩).elim
  obtain ⟨i,Q,t⟩ := i
  obtain ⟨j,W,s⟩ := j
  change i = j at he
  subst j
  have ht := ((L.R i).mem_retained.mp t.property).1
  have hs := ((L.R i).mem_retained.mp s.property).1
  exact Set.disjoint_left.mp ((L.A i).reflected _ ht _ hs)
    ((L.R i).core_sub Q.property _ hi) ((L.R i).core_sub W.property _ hj)

theorem ae_cover : ∀ᵐ z ∂volume, z ∈ P →
    ∃ i : L.Row, z ∈ (L.brick i).core ∨ -z ∈ (L.brick i).core := by
  classical
  filter_upwards [ae_all_iff.mpr fun i => (L.R i).ae_cover] with z h hz
  let T := Finset.univ.filter fun i => z ∈ (L.A i).region
  have ht (i) : i ∈ T ↔ z ∈ (L.A i).region := by simp [T]
  obtain ⟨j,hj⟩ := L.covers z hz
  have hn : T.Nonempty := ⟨j,(ht _).mpr hj⟩
  let i := T.min' hn
  have hno : z ∉ old L.A i := by
    rintro ⟨l,hl,hh⟩
    exact hl.not_ge (T.min'_le l ((ht _).mpr hh))
  obtain ⟨Q,hQ,t,ht,hz⟩ := h i ((ht _).mp (T.min'_mem hn)) hno
  exact ⟨⟨i,⟨Q,hQ⟩,⟨t,ht⟩⟩,hz⟩

end Assembly

theorem Refinement.offset_zero (hN : 0 < N) {A : Fin n → Packet B} {i : Fin n}
    (R : Refinement A i) (Q : Brick d) (hQ : Q ∈ R.cells) :
    (∑ t ∈ R.retained Q, tcharge N (-t) (P ∩ (Q.translate t).carrier)) = 0 := by
  let U := fun t => move (-t) (P ∩ (Q.translate t).carrier)
  have hc : Convex ℝ Q.core := by rw [← Q.interior_eq]; exact Q.convex.interior
  obtain ⟨k,hk⟩ := (R.closed hQ).count_constant hc
  have he : ∀ᵐ z ∂volume, ∑ t ∈ R.retained Q, flag (U t) z = k * flag Q.carrier z := by
    filter_upwards [hk,Q.core_ae] with z hz h
    by_cases hm : z ∈ Q.carrier
    · have hfull := hz (h.symm ▸ hm)
      rw [flag_of_mem hm,mul_one,← hfull]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hh := (Q.carrier_mem_move t z).mpr hm
      unfold U
      rw [flag_move,sub_neg_eq_add]
      by_cases hp : z+t ∈ P
      · exact (flag_of_mem (show z+t ∈ P ∩ (Q.translate t).carrier from ⟨hp,hh⟩)).trans
          (flag_of_mem hp).symm
      · exact (flag_of_notMem (show z+t ∉ P ∩ (Q.translate t).carrier from fun h => hp h.1)).trans
          (flag_of_notMem hp).symm
    · rw [flag_of_notMem hm,mul_zero]
      refine Finset.sum_eq_zero fun t _ => flag_of_notMem ?_
      unfold U
      rw [mem_move,sub_neg_eq_add,Set.mem_inter_iff,Q.carrier_mem_move]
      exact fun he => hm he.2
  have hbounded (t) (_ : t ∈ R.retained Q) : Bornology.IsBounded (U t) :=
    bounded_move _ (B.compact.isBounded.subset inter_subset_left)
  have hs := tcharge_count hN 0 hbounded Q.bounded he
  rw [tcharge_boxStep hN _ Q.step,smul_zero] at hs
  simpa only [U,tcharge_moved,zero_add] using hs

theorem Assembly.offset_zero (L : Assembly B n) (hN : 0 < N) :
    (∑ i : L.Row, tcharge N (L.offset i) (P ∩ (L.brick i).carrier)) = 0 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun Q _ => ?_
  exact (Finset.sum_coe_sort ((L.R i).retained Q.val) (fun t =>
    tcharge N (-t) (P ∩ (Q.val.translate t).carrier))).trans
      ((L.R i).offset_zero hN Q.val Q.property)

end Packet
end RieszBases.Construction
