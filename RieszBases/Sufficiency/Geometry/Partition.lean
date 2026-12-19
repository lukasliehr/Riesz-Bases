module

public import RieszBases.Sufficiency.Geometry.Assembly

@[expose] public section

/-!
# The two counts of the translated cells

Before translating, the intersections and their reflections cover P a.e.
with multiplicity one. After translating, the total charge is zero by
local cancellation on each prototype. Their difference gives the
counting identity required for subdivision.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace RieszBases.Construction.Packet.Assembly

open Criterion Cuts

variable {d n N : ℕ} {P : Set (Space d)} {B : Normal P} (L : Assembly B n)

def piece (i : L.Row) := P ∩ (L.brick i).carrier

def pieceOpen (i : L.Row) := P ∩ (L.brick i).core

def pair (i : L.Row) (s : Bool) :=
  if s then L.pieceOpen i else -(L.pieceOpen i)

theorem piece_bounded (i : L.Row) : Bornology.IsBounded (L.piece i) :=
  B.compact.isBounded.subset inter_subset_left

theorem piece_eq (i : L.Row) : L.pieceOpen i =ᵐ[volume] L.piece i := by
  filter_upwards [(L.brick i).core_ae] with x hx
  exact propext (and_congr Iff.rfl (iff_of_eq hx))

theorem pair_sub (i : L.Row) (s : Bool) : L.pair i s ⊆ P := by
  intro x hx
  cases s
  · have hh : -x ∈ L.pieceOpen i := hx
    simpa using B.sym _ hh.1
  · exact (show x ∈ L.pieceOpen i from hx).1

theorem pair_unique (i j : L.Row) (s t : Bool) {x : Space d}
    (hi : x ∈ L.pair i s) (hj : x ∈ L.pair j t) : (i,s) = (j,t) := by
  cases s <;> cases t
  · have hi' : -x ∈ (L.brick i).core := (show -x ∈ L.pieceOpen i from hi).2
    have hj' : -x ∈ (L.brick j).core := (show -x ∈ L.pieceOpen j from hj).2
    have he : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (L.separate i j hn) hi' hj'
    rw [he]
  · exact (Set.disjoint_left.mp (L.reflected j i) (show x ∈ L.pieceOpen j from hj).2
      (show -x ∈ L.pieceOpen i from hi).2).elim
  · exact (Set.disjoint_left.mp (L.reflected i j) (show x ∈ L.pieceOpen i from hi).2
      (show -x ∈ L.pieceOpen j from hj).2).elim
  · have he : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (L.separate i j hn) (show x ∈ L.pieceOpen i from hi).2
        (show x ∈ L.pieceOpen j from hj).2
    rw [he]

theorem pair_cover : ∀ᵐ z ∂volume, z ∈ P → ∃ j : L.Row × Bool, z ∈ L.pair j.1 j.2 := by
  filter_upwards [L.ae_cover] with z hz hp
  obtain ⟨i,h|h⟩ := hz hp
  · exact ⟨(i,true),show z ∈ L.pieceOpen i from ⟨hp,h⟩⟩
  · exact ⟨(i,false),show -z ∈ L.pieceOpen i from ⟨B.sym z hp,h⟩⟩

theorem count_once (hN : 0 < N) : ∑ i, tcharge N 0 (L.piece i) = charge N P := by
  classical
  let U := fun j : L.Row × Bool => L.pair j.1 j.2
  have hh : ∀ᵐ x ∂volume, ∑ j, flag (U j) x = 1 * flag P x := by
    filter_upwards [L.pair_cover] with x hx
    by_cases h : x ∈ P
    · obtain ⟨j,hj⟩ := hx h
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),flag_of_mem hj,flag_of_mem h,one_mul]
      intro k _ hne
      exact flag_of_notMem fun hk => hne (L.pair_unique k.1 j.1 k.2 j.2 hk hj)
    · rw [flag_of_notMem h,mul_zero]
      exact Finset.sum_eq_zero fun j _ => flag_of_notMem fun hj => h (L.pair_sub _ _ hj)
  have he := charge_count hN (fun j _ => B.compact.isBounded.subset (L.pair_sub j.1 j.2))
    B.compact.isBounded hh
  rw [one_smul,Fintype.sum_prod_type] at he
  rw [← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, ← tcharge_congr N 0 (L.piece_eq i),tcharge_zero]
  rfl

theorem balance (hN : 0 < N) :
    charge N P + ∑ i, changeCost N (L.offset i) (L.piece i) = 0 := by
  unfold changeCost
  rw [Finset.sum_sub_distrib,L.count_once hN]
  have h : ∑ i, tcharge N (L.offset i) (L.piece i) = 0 := L.offset_zero hN
  rw [h]; abel

theorem discard {i : L.Row} (hi : ¬(interior (L.piece i)).Nonempty) : BoxStep (L.piece i) := by
  have he : L.piece i =ᵐ[volume] ∅ := by
    have hh := interior_ae_eq_of_null_frontier
      ((B.convex.inter (L.brick i).convex).addHaar_frontier volume)
    rw [show interior (P ∩ (L.brick i).carrier) = ∅ from Set.not_nonempty_iff_eq_empty.mp hi] at hh
    exact hh.symm
  exact ⟨L.piece_bounded _,∅,he,fun _ => ∅,fun _ _ _ => Iff.rfl⟩

def full : Finset L.Row := by
  classical
  exact Finset.univ.filter fun i => (interior (L.piece i)).Nonempty

theorem full_iff (i : L.Row) : i ∈ L.full ↔ (interior (L.piece i)).Nonempty := by
  classical
  simp [full]

theorem full_balance (hN : 0 < N) :
    charge N P + ∑ i ∈ L.full, changeCost N (L.offset i) (L.piece i) = 0 := by
  rw [Finset.sum_subset (Finset.subset_univ _) ?_]
  · exact L.balance hN
  · intro j _ hj
    exact changeCost_boxStep hN _ (L.discard (mt (L.full_iff _).mpr hj))

theorem full_cover : ∀ x ∈ P, ∃ i ∈ L.full,
    x ∈ (L.brick i).carrier ∨ -x ∈ (L.brick i).carrier := by
  let Z := ⋃ i ∈ L.full, (L.brick i).carrier ∪ -(L.brick i).carrier
  have hz : IsClosed Z := by
    apply Set.Finite.isClosed_biUnion L.full.finite_toSet
    intro i _
    exact (L.brick i).closed.union (L.brick i).closed.neg
  have ha : ∀ᵐ x ∂volume, x ∈ P → x ∈ Z := by
    have hgood : ∀ᵐ x ∂volume, ∀ i, x ∈ L.piece i → i ∈ L.full := by
      rw [ae_all_iff]
      intro i
      have hh : interior (L.piece i) =ᵐ[volume] L.piece i :=
        interior_ae_eq_of_null_frontier ((B.convex.inter (L.brick i).convex).addHaar_frontier volume)
      filter_upwards [hh] with x hx hp
      exact (L.full_iff i).mpr ⟨x,hx.symm ▸ hp⟩
    filter_upwards [L.ae_cover,hgood,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      hgood] with x hx hh hneg hp
    obtain ⟨i,hi|hi⟩ := hx hp
    · have h := (L.brick i).sub hi
      exact Set.mem_iUnion₂.mpr ⟨i,hh i ⟨hp,h⟩,Or.inl h⟩
    · have h := (L.brick i).sub hi
      exact Set.mem_iUnion₂.mpr ⟨i,hneg i ⟨B.sym x hp,h⟩,Or.inr h⟩
  have hsub : interior P ⊆ Z := by
    intro x hx
    by_contra hn
    have ho : IsOpen (interior P ∩ Zᶜ) := isOpen_interior.inter hz.isOpen_compl
    have hpos := ho.measure_pos volume (show (interior P ∩ Zᶜ).Nonempty from ⟨x,hx,hn⟩)
    obtain ⟨z,⟨hz',hz''⟩,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae ha)
    exact hz'' (he (interior_subset hz'))
  have hfull := closure_minimal hsub hz
  rw [B.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,B.origin_interior⟩,
    B.compact.isClosed.closure_eq] at hfull
  intro x hx
  obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hfull hx)
  exact ⟨i,hi,he⟩

end RieszBases.Construction.Packet.Assembly
