module

public import RieszBases.Sufficiency.Geometry.BoxCharge

@[expose] public section

/-!
# Additivity of the counting identities

The charge of an almost everywhere k-fold cover is k times the charge
of the target. All lattice sums can be taken over the same finite set
of indices, since there are finitely many bounded sets.
-/

open Filter MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace RieszBases.Construction

open Criterion Cuts

variable {N d : ℕ} {ι : Type*} {S T : Set (Space d)}

def flag (S : Set (Space d)) (x : Space d) : ℤ := S.indicator (fun _ => (1 : ℤ)) x

theorem flag_of_mem {x : Space d} (h : x ∈ S) : flag S x = 1 :=
  Set.indicator_of_mem h _

theorem flag_of_notMem {x : Space d} (h : x ∉ S) : flag S x = 0 :=
  Set.indicator_of_notMem h _

theorem flag_move (t x : Space d) (S : Set (Space d)) :
    flag (move t S) x = flag S (x-t) := by
  classical
  simp only [flag,Set.indicator,mem_move]

theorem flag_neg (x : Space d) (S : Set (Space d)) : flag (-S) x = flag S (-x) := by
  classical
  simp only [flag,Set.indicator,Set.mem_neg]

theorem move_ae (t : Space d) (h : S =ᵐ[volume] T) : move t S =ᵐ[volume] move t T := by
  filter_upwards [(measurePreserving_sub_right volume t).quasiMeasurePreserving.ae h]
    with x hx
  apply propext
  rw [mem_move,mem_move]
  exact iff_of_eq hx

theorem neg_ae (h : S =ᵐ[volume] T) : -S =ᵐ[volume] -T :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h

theorem tcharge_congr (N : ℕ) (t : Space d) (h : S =ᵐ[volume] T) :
    tcharge N t S = tcharge N t T := by
  rw [tcharge,tcharge,charge_congr N (move_ae t h),charge_congr N (neg_ae (move_ae t h))]

theorem changeCost_congr (N : ℕ) (t : Space d) (h : S =ᵐ[volume] T) :
    changeCost N t S = changeCost N t T := by
  rw [changeCost,changeCost,tcharge_congr N t h,tcharge_congr N 0 h]

theorem changeCost_boxStep (hN : 0 < N) (t : Space d) (h : BoxStep S) :
    changeCost N t S = 0 := by
  rw [changeCost,tcharge_boxStep hN t h,tcharge_boxStep hN 0 h,sub_self]

theorem charge_count (hN : 0 < N) {s : Finset ι} {U : ι → Set (Space d)}
    {k : ℤ} (hb : ∀ i ∈ s, Bornology.IsBounded (U i)) (ht : Bornology.IsBounded T)
    (h : ∀ᵐ x ∂volume, ∑ i ∈ s, flag (U i) x = k * flag T x) :
    ∑ i ∈ s, charge N (U i) = k • charge N T := by
  classical
  let L := (⋃ y ∈ cube N d, fibre N T y) ∪
    ⋃ i ∈ s, ⋃ y ∈ cube N d, fibre N (U i) y
  have hf : L.Finite := (fibres_finite hN ht).union
    (s.finite_toSet.biUnion fun i hi => fibres_finite hN (hb i hi))
  simp only [charge,← map_sum,← map_zsmul]
  apply countClass_congr
  filter_upwards [ae_restrict_mem (μ := volume) measurable_cube,
    ae_restrict_of_ae (ae_lattice N h)] with y hy hh
  have h₁ (i) (hi : i ∈ s) : periodize N (U i) y =
      ∑ m ∈ hf.toFinset, flag (U i) (y + scaled N m) := by
    refine periodize_eq_sum _ _ _ _ fun m hm => hf.mem_toFinset.mpr (Or.inr ?_)
    exact Set.mem_iUnion₂.mpr ⟨i,hi,Set.mem_iUnion₂.mpr ⟨y,hy,hm⟩⟩
  have h₂ : periodize N T y = ∑ m ∈ hf.toFinset, flag T (y + scaled N m) :=
    periodize_eq_sum _ _ _ _ fun m hm =>
      hf.mem_toFinset.mpr (Or.inl (Set.mem_iUnion₂.mpr ⟨y,hy,hm⟩))
  rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_congr rfl h₁,h₂,
    Finset.mul_sum,Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => hh m

theorem tcharge_count (hN : 0 < N) (t : Space d) {s : Finset ι} {U : ι → Set (Space d)}
    {k : ℤ} (hb : ∀ i ∈ s, Bornology.IsBounded (U i)) (ht : Bornology.IsBounded T)
    (h : ∀ᵐ x ∂volume, ∑ i ∈ s, flag (U i) x = k * flag T x) :
    ∑ i ∈ s, tcharge N t (U i) = k • tcharge N t T := by
  have hh : ∀ᵐ x ∂volume, ∑ i ∈ s, flag (move t (U i)) x = k * flag (move t T) x := by
    simp_rw [flag_move]
    exact (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae h
  have hg : ∀ᵐ x ∂volume, ∑ i ∈ s, flag (-(move t (U i))) x = k * flag (-(move t T)) x := by
    simp_rw [flag_neg]
    exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hh
  simp only [tcharge,Finset.sum_add_distrib,zsmul_add]
  exact congrArg₂ (· + ·)
    (charge_count hN (fun i hi => bounded_move t (hb i hi)) (bounded_move t ht) hh)
    (charge_count hN (fun i hi => (bounded_move t (hb i hi)).neg) (bounded_move t ht).neg hg)

theorem changeCost_count (hN : 0 < N) (t : Space d) {s : Finset ι} {U : ι → Set (Space d)}
    {k : ℤ} (hb : ∀ i ∈ s, Bornology.IsBounded (U i)) (ht : Bornology.IsBounded T)
    (h : ∀ᵐ x ∂volume, ∑ i ∈ s, flag (U i) x = k * flag T x) :
    ∑ i ∈ s, changeCost N t (U i) = k • changeCost N t T := by
  simp only [changeCost,Finset.sum_sub_distrib,tcharge_count hN _ hb ht h,zsmul_sub]

theorem tcharge_union (hN : 0 < N) (t : Space d)
    (hs : Bornology.IsBounded S) (ht : Bornology.IsBounded T)
    (h : ∀ᵐ x ∂volume, x ∈ S → x ∉ T) :
    tcharge N t (S ∪ T) = tcharge N t S + tcharge N t T := by
  have hd : ∀ᵐ x ∂volume, x ∈ move t S → x ∉ move t T := by
    simp_rw [mem_move]
    exact (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae h
  have hn : ∀ᵐ x ∂volume, x ∈ -(move t S) → x ∉ -(move t T) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hd
  rw [tcharge,tcharge,tcharge,move,Set.image_union,← move,← move,show -(move t S ∪ move t T) = -(move t S) ∪ -(move t T) by ext; rfl,
    charge_union hN (bounded_move _ hs) (bounded_move _ ht) hd,
    charge_union hN (bounded_move _ hs).neg (bounded_move _ ht).neg hn,add_add_add_comm]

end RieszBases.Construction
