module

public import RieszBases.Sufficiency.Geometry.BoxCharge

@[expose] public section

/-!
# Translating the height criterion to the geometry of the remainders

The sum of the signed layer counts is the sum of changes of the
translated remainders, by summation by parts. The auxiliary layers in
the cut construction are boxes or rectangular step sets, so they give
zero here.
-/

open Filter MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace RieszBases.Construction

open Criterion Cuts

variable {N d J : ℕ} {a b η : ℝ} {P A Z : Set (Space d)} {B : Normal P}

theorem count_added (hN : 0 < N) (R : Steps d J) (H : Patch N P A Z)
    (hA : Bornology.IsBounded A) (ha : R.Admissible H) (j : Fin J) :
    countClass N d (fun y => ((R.added N j y).ncard : ℤ)) = tcharge N (R.t j) (R.layer j) := by
  let S : Bool → Set (Space d) := fun s => {x | signed s x - R.t j ∈ R.layer j}
  have ht : S true = move (R.t j) (R.layer j) := by ext x; simp [S,signed,mem_move]
  have hf : S false = -move (R.t j) (R.layer j) := by
    ext x
    change -x - R.t j ∈ R.layer j ↔ -x ∈ move (R.t j) (R.layer j)
    rw [mem_move]
  have hcount (y : Space d) :
      ((R.added N j y).ncard : ℤ) = periodize N (S true) y + periodize N (S false) y := by
    let T := fun s => (Prod.mk s) '' fibre N (S s) y
    have hfin (s) : (T s).Finite := (fibre_finite hN (R.added_bounded H hA ha j s) y).image _
    have hd : Pairwise (Function.onFun Disjoint T) := by
      intro s t hst
      apply Set.disjoint_left.mpr
      rintro _ ⟨i,_,rfl⟩ ⟨k,_,he⟩
      exact hst (congrArg Prod.fst he.symm)
    have hE : R.added N j y = ⋃ s, T s := R.added_eq N j y
    rw [hE,Set.ncard_iUnion_of_finite hfin hd,finsum_eq_sum_of_fintype,Fintype.sum_bool]
    have he (s) : (T s).ncard = (fibre N (S s) y).ncard :=
      Set.ncard_image_of_injective _ fun _ _ h => congrArg Prod.snd h
    rw [he,he,Nat.cast_add]
    rfl
  rw [tcharge,charge,charge,← map_add]
  exact congrArg (countClass N d) (funext fun y => by rw [hcount,ht,hf,Pi.add_apply])

theorem height_eq (hN : 0 < N) (R : Steps d J) (H : Patch N P A Z)
    (hA : BoxStep A) (ha : R.Admissible H) :
    countClass N d (R.height N P A) = charge N P + ∑ j, tcharge N (R.t j) (R.layer j) := by
  have he : R.height N P A = periodize N P - (periodize N A + periodize N A)
      + ∑ j, fun y => ((R.added N j y).ncard : ℤ) := by
    funext y
    simp only [Steps.height,periodize,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,two_mul]
  rw [he,map_add,map_sub,map_add,show countClass N d (periodize N A) = 0 from
    charge_boxStep hN hA,add_zero,sub_zero,map_sum]
  exact congrArg (countClass N d (periodize N P) + ·) (Finset.sum_congr rfl fun j _ =>
    count_added hN R H hA.1 ha j)

/-- The extra steps introduced by realizing a cut plan contribute nothing. -/
theorem rectangular_of_realized (hN : 0 < N) (H : Patch N P (cube0 d a) Z)
    (L : Plan d J) (hL : L.Realized H)
    (hc : charge N P + ∑ i, tcharge N (L.t i) (L.layer i) = 0) :
    ∃ (n : ℕ) (R : Steps d n), R.Admissible H ∧ R.RectangularHeight N P (cube0 d a) := by
  obtain ⟨n,R,hr,he⟩ := hL
  refine ⟨n,R,hr,countClass_zero.mp ?_⟩
  rw [height_eq hN R H (boxStep_cube0 d a) hr,he (tcharge N) (fun t _ => tcharge_boxStep hN t),hc]

/-- A single set of steps with the prescribed count works for every patch
if the cut construction returns steps independent of the patch. When the
steps depend on it, the analytic conclusion below only needs one patch. -/
theorem admits_of_realized (hN : 0 < N) (hp : IsCompact P) (hZ : P ⊆ Z)
    (H : Patch N P (cube0 d a) Z) (L : Plan d J) (hL : L.Realized H)
    (hc : charge N P + ∑ i, tcharge N (L.t i) (L.layer i) = 0) :
    AdmitsRieszBasisOfExponentials P := by
  obtain ⟨n,R,hm,hr⟩ := rectangular_of_realized hN H L hL hc
  exact (Stage.mk H R hN hp (cube0_bounded d a) (fun x =>
    ⟨cube0_neg,fun h => by simpa using cube0_neg h⟩) hZ hm hr).admits

/-- Summation by parts with an arbitrary final dummy translation. -/
theorem sum_charge_layers {U : Fin (J+1) → Set (Space d)} (t : Fin (J+1) → Space d)
    (hN : 0 < N) (hfirst : BoxStep (U 0)) (hlast : BoxStep (U (Fin.last J)))
    (hn : Antitone U) :
    (∑ i : Fin J, tcharge N (t i.castSucc) (U i.castSucc \ U i.succ)) =
    ∑ i : Fin J, changeCost N (t i.succ - t i.castSucc) (move (t i.castSucc) (U i.succ)) := by
  have hb (i : Fin (J+1)) : Bornology.IsBounded (U i) := hfirst.1.subset (hn (Fin.zero_le _))
  have hs : ∑ i : Fin J, tcharge N (t i.castSucc) (U i.castSucc) =
      ∑ i : Fin J, tcharge N (t i.succ) (U i.succ) := by
    let f := fun i => tcharge N (t i) (U i)
    have he := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
    simp only [f,tcharge_boxStep hN _ hfirst,tcharge_boxStep hN _ hlast,add_zero,zero_add] at he
    exact he
  have hd (i : Fin J) : tcharge N (t i.castSucc) (U i.castSucc \ U i.succ) =
      tcharge N (t i.castSucc) (U i.castSucc) - tcharge N (t i.castSucc) (U i.succ) :=
    tcharge_sdiff hN _ (hb _) (hn (Fin.castSucc_le_succ i))
  simp_rw [hd, changeCost, tcharge_moved, sub_add_cancel,zero_add,Finset.sum_sub_distrib,hs]

theorem plan_charge {C : Centers B η} {L : Plan d J} (h : L.Valid C a b)
    (hN : 0 < N) (t : Fin (J+1) → Space d) (ht : ∀ i : Fin J, t i.castSucc = L.t i) :
    (∑ i, tcharge N (L.t i) (L.layer i)) =
    ∑ i : Fin J, changeCost N (t i.succ - L.t i) (move (L.t i) (L.U i.succ)) := by
  have hu : Antitone L.U := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i x hx
    exact ((h.update i x).mp hx).1
  have hfirst : BoxStep (L.U 0) := by rw [h.start]; exact boxStep_cube0 _ _
  simpa only [ht,Plan.layer] using sum_charge_layers t hN hfirst h.finish hu

end RieszBases.Construction
