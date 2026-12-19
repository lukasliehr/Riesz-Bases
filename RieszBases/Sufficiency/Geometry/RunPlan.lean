module

public import RieszBases.Sufficiency.Geometry.Run
public import RieszBases.Sufficiency.Subdivision.Defs

@[expose] public section

/-!
# Summing the changes and extracting a legal cut plan
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace RieszBases.Construction

open Criterion Cuts Subdivision

variable {d n m N K k : ℕ} {a b c δ ε η : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S T U D D' : Set (Space d)} {f : Fin n → Op d}

namespace Sequence

def plan (S : Set (Space d)) (f : Fin n → Op d) : Plan d n where
  U := Fin.cons S (fun i => (f i).dst)
  t i := (f i).t
  W i := (f i).W
  tests i := (f i).tests
  check i := (f i).check

theorem dst (S : Set (Space d)) (f : Fin n → Op d) (i : Fin n) :
    (plan S f).U i.succ = (f i).dst := by simp [plan]

theorem src (h : Sequence S T f) (i : Fin n) : (plan S f).U i.castSucc = (f i).src := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h.start _ rfl]
      rfl
    · rw [Fin.castSucc_succ,dst,h.next j.castSucc j.succ rfl]

theorem last (h : Sequence S T f) (hn : 0 < n) :
    (plan S f).U (Fin.last n) = T := by
  cases n with
  | zero => omega
  | succ n =>
    rw [show Fin.last (n+1) = (Fin.last n).succ from rfl, dst]
    exact h.finish _ rfl

theorem amount_sum (h : Sequence S T f) (hn : 0 < n) (hN : 0 < N)
    (hb : ∀ i, Bornology.IsBounded (f i).src) (hl : ∀ i, (f i).Legal C a δ ε K)
    (t : Fin n → Space d) (t₀ t₁ : Space d)
    (start : ∀ i, i.val = 0 → (f i).t = t₀)
    (next : ∀ i j, i.val+1 = j.val → t i = (f j).t)
    (finish : ∀ i, i.val+1 = n → t i = t₁) :
    ∑ i, (f i).amount N = tcharge N t₀ S - tcharge N t₁ T +
      ∑ i, changeCost N (t i - (f i).t) (move (f i).t (f i).dst) := by
  let g : Fin (n+1) → Counts N d := Fin.cons (tcharge N t₀ S)
    (fun i => tcharge N (t i) (f i).dst)
  have he (i : Fin n) : g i.castSucc = tcharge N (f i).t (f i).src := by
    by_cases hi : i.val = 0
    · rw [start i hi,h.start i hi]
      rw [show i.castSucc = 0 by ext; exact hi]
      rfl
    · let j : Fin n := ⟨i.val-1,by omega⟩
      have hji : j.val + 1 = i.val := by dsimp [j]; omega
      rw [← h.next j i hji,← next j i hji,show i.castSucc = j.succ by ext; exact hji.symm]
      simp only [g,Fin.cons_succ]
  have hlast : g (Fin.last n) = tcharge N t₁ T := by
    let i : Fin n := ⟨n-1,by omega⟩
    have hh : i.val + 1 = n := by dsimp [i]; omega
    rw [show Fin.last n = i.succ by ext; exact hh.symm]
    simp only [g,Fin.cons_succ,finish i hh,h.finish i hh]
  have ht := (Fin.sum_univ_castSucc g).symm.trans (Fin.sum_univ_succ g)
  rw [hlast,show g 0 = tcharge N t₀ S from rfl] at ht
  have hh (i : Fin n) : (f i).amount N =
      (g i.castSucc - g i.succ) +
        changeCost N (t i - (f i).t) (move (f i).t (f i).dst) := by
    rw [(f i).amount_eq hN (hb i) (hl i),he,changeCost,tcharge_moved,sub_add_cancel,
      tcharge_moved,zero_add,show g i.succ = tcharge N (t i) (f i).dst by simp [g]]
    abel
  simp_rw [hh,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  congr 1
  exact sub_eq_sub_iff_add_eq_add.mpr ht

end Sequence

theorem Run.plan {z : Counts N d} (h : Run C a δ ε K N (cube0 d b) T D k c z)
    (ht : BoxStep T) (hk : k ≤ K) :
    ∃ (J : ℕ) (L : Plan d J) (R : Fin J → ℝ), L.Valid C a b ∧ L.Budget R c δ ε K ∧
      ∑ j, tcharge N (L.t j) (L.layer j) = z := by
  obtain ⟨n,f,hn,hs,hl,_,hsep,htot,hcost,hz⟩ := h
  let L := Sequence.plan (cube0 d b) f
  have hstart : L.U 0 = cube0 d b := rfl
  have hsrc (i : Fin n) : L.U i.castSucc = (f i).src := hs.src i
  have hdst (i : Fin n) : L.U i.succ = (f i).dst := Sequence.dst _ _ _
  have hV (i : Fin n) : L.V i = (f i).V := rfl
  refine ⟨n,L,fun i => (f i).radius,?_,?_,?_⟩
  · refine ⟨hstart,?_,?_,?_,?_,fun i => (hl i).away,hsep⟩
    · rw [show L.U _ = _ from hs.last hn]
      exact ht
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hstart]
        simp only [cube0,Set.ofPred_forall]
        exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
      · rw [hdst]
        exact (hl j).meas
    · intro j
      rw [hsrc]
      exact (hl j).window
    · intro j
      rw [hsrc,hdst,hV]
      exact (hl j).update
  · exact ⟨hcost,htot.trans hk,fun i => (hl i).radius,fun i => (hl i).near,
      fun i => (hl i).feasible,fun i => (hl i).width,fun i => (hl i).quadrants⟩
  · rw [← hz]
    exact Finset.sum_congr rfl fun i _ => by rw [Plan.layer,hsrc,hdst]; rfl

end RieszBases.Construction
