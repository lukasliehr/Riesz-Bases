module

public import RieszBases.Sufficiency.Cuts.Script

@[expose] public section

/-!
# Compiling the programmed tests

The reserved last translation discards the terminal box. Every site
test, including the reserved one, takes values in a disjoint signed
zone. Tests of P take place away from these zones.
-/
open Set MeasureTheory Filter Module

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d J K : ℕ} {a b η : ℝ} {P A Z : Set (Space d)}
    {B : Normal P} {C : Centers B η} {S : State d} {L : Plan d J}

def SiteUse (L : Plan d J) (a : ℝ) (N : ℕ)
    (Q : Fin J → Finset (Index d)) (t : Space d) (j : Fin (J+1))
    (s : Bool) (l : Index d) (z : Space d) : Prop :=
  (∃ i : Fin J, j = i.castSucc ∧ l ∈ Q i ∧ signed s z - scaled N l ∈ L.W i) ∨
    (j = Fin.last J ∧ l = 0 ∧ signed s z - t ∈ cube0 d a)

structure Ready (C : Centers B η) (a : ℝ) (N : ℕ) (L : Plan d J) (S : State d)
    (Q : Fin J → Finset (Index d)) (t : Space d) : Prop where
  test : ∀ i, ∀ z ∈ L.W i, z ∈ L.V i ↔ ∀ l ∈ Q i, z + scaled N l ∈ S.occupied P
  hit : ∀ j s l z, SiteUse L a N Q t j s l z → z ∈ C.enlarged a ∧ C.testZone z
  unique : ∀ j s l k r u z, SiteUse L a N Q t j s l z → SiteUse L a N Q t k r u z →
    j = k ∧ s = r ∧ l = u
  final : ∀ z ∈ cube0 d a, z + t ∉ S.occupied P

namespace Plan

variable (L : Plan d J) (Q : Fin J → Finset (Index d)) (t : Space d)

open scoped Classical in
def testList (i : Fin J) := if L.check i then insert 0 (Q i) else Q i

theorem mem_testList (i : Fin J) (l : Index d) :
    l ∈ L.testList Q i ↔ l ∈ Q i ∨ L.check i ∧ l = 0 := by
  classical
  by_cases h : L.check i <;> simp [testList,h,or_comm]

def extended : Steps d (J+1) :=
  ⟨Fin.snoc L.U ∅,Fin.snoc L.t t,Fin.snoc (L.testList Q) {0}⟩

@[simp] theorem ext_U (i : Fin (J+1)) :
    (L.extended Q t).U i.castSucc = L.U i := by simp [extended]

@[simp] theorem ext_Λ (i : Fin J) :
    (L.extended Q t).Λ i.castSucc = L.testList Q i := by simp [extended]

@[simp] theorem ext_t (i : Fin J) :
    (L.extended Q t).t i.castSucc = L.t i := by simp [extended]

@[simp] theorem ext_layer (i : Fin J) :
    (L.extended Q t).layer i.castSucc = L.layer i := by
  rw [Steps.layer,← Fin.castSucc_succ,ext_U,ext_U]
  rfl

@[simp] theorem ext_last_layer :
    (L.extended Q t).layer (Fin.last J) = L.U (Fin.last J) := by
  rw [Steps.layer,ext_U,show (Fin.last J).succ = Fin.last (J+1) from rfl]
  simp [extended]

theorem ext_nested (h : L.Valid C a b) : Antitone (L.extended Q t).U := by
  have hu : Antitone L.U := by
    intro i j
    induction j using Fin.induction with
    | zero =>
      intro hi
      obtain rfl : i = 0 := le_antisymm hi (Fin.zero_le _)
      exact le_rfl
    | succ k ih =>
      intro hi
      rcases hi.eq_or_lt with rfl | hi
      · exact le_rfl
      have hik : i ≤ k.castSucc := Nat.le_of_lt_succ hi
      exact fun _ hx => ih hik ((h.update k _).mp hx).1
  intro i j hij
  cases j using Fin.lastCases
  · simp [extended]
  · rename_i k
    cases i using Fin.lastCases
    · exact ((Fin.castSucc_lt_last k).not_ge hij).elim
    · rw [ext_U,ext_U]; exact hu hij

theorem ext_start (h : L.Valid C a b) :
    (L.extended Q t).U 0 = cube0 d b := by
  rw [show (0 : Fin (J+2)) = (0 : Fin (J+1)).castSucc from rfl,ext_U,h.start]

theorem ext_measurable (h : L.Valid C a b) (i : Fin (J+2)) :
    MeasurableSet ((L.extended Q t).U i) := by
  cases i using Fin.lastCases
  · simp [extended]
  · simpa using h.measurable _

theorem ext_cost (h : L.Valid C a b)
    {G : Type} [AddCommMonoid G] (f : Space d → Set (Space d) → G)
    (hf : ∀ t S, BoxStep S → f t S = 0) :
    ∑ i, f ((L.extended Q t).t i) ((L.extended Q t).layer i) =
      ∑ i, f (L.t i) (L.layer i) := by
  rw [Fin.sum_univ_castSucc,ext_last_layer,hf _ _ h.finish,add_zero]
  simp

end Plan


namespace Ready

open Script
variable {Q : Fin J → Finset (Index d)} {t : Space d}

theorem away_signed (s : Bool) {x : Space d} (h : signed s x ∈ C.away) :
    x ∈ C.away := by
  cases s
  · intro i
    have := h i
    simpa [signed,and_comm] using this
  · exact h

theorem away_not_test {x : Space d} (h : x ∈ C.away) : ¬C.testZone x := by
  rintro ⟨i,hi|hi⟩
  · exact (h i).1 (hi.mono (by linarith [C.pos]))
  · exact (h i).2 (hi.mono (by linarith [C.pos]))

theorem signed_scaled (N : ℕ) (s : Bool) (m : Index d) :
    scaled N (signed s m) = signed s (scaled N m) := by
  cases s <;> simp [signed]

theorem signed_at (s : Bool) (y : Space d) (m l : Index d) :
    signed s (y + scaled N (index (s,m) l)) =
      signed s (y + scaled N m) + scaled N l := by
  simp only [index,scaled_add,signed_scaled,← add_assoc,signed_add,signed_involutive]

theorem index_zero (s : Bool) (m : Index d) : index (s,m) 0 = m := by
  cases s <;> simp [index,signed]

theorem window (h : L.Valid C a b) (y : Space d) (i : Fin J) (s : Bool) (m : Index d)
    (hp : (s,m) ∈ (L.extended Q t).added N i.castSucc y) :
    signed s (y + scaled N m) ∈ L.W i := by
  have hm : signed s (y + scaled N m) - L.t i ∈ L.layer i := by
    simpa only [Steps.added,Set.mem_preimage,Steps.undo,Plan.ext_t,Plan.ext_layer] using hp
  simpa using h.window i _ hm.1

theorem use (h : L.Valid C a b) (hb : b ≤ a) (y : Space d)
    (j : Fin (J+1)) (s : Bool) (m : Index d)
    (hp : (s,m) ∈ (L.extended Q t).added N j y)
    (l : Index d) (hl : l ∈ (L.extended Q t).Λ j) :
    let z := y + scaled N (index (s,m) l)
    SiteUse L a N Q t j s l z ∨ (l = 0 ∧ z ∈ C.away ∧ z ∈ C.enlarged a) := by
  cases j using Fin.lastCases
  · left
    have hl' : l = 0 := by simpa [Plan.extended] using hl
    subst l
    rw [index_zero]
    have hm : signed s (y + scaled N m) - t ∈ L.U (Fin.last J) := by
      rw [Steps.added,Plan.ext_last_layer] at hp
      simpa [Steps.undo,Plan.extended] using hp
    right
    refine ⟨rfl,rfl,cube0_mono hb ?_⟩
    rw [← L.ext_start Q t h]
    apply L.ext_nested Q t h (Fin.zero_le (Fin.last J).castSucc)
    rwa [Plan.ext_U]
  · rename_i i
    have hw := window h y i s m hp
    rw [Plan.ext_Λ,Plan.mem_testList] at hl
    rcases hl with hq | ⟨hc,rfl⟩
    · left; left
      exact ⟨i,rfl,hq,by rw [signed_at,add_sub_cancel_right]; exact hw⟩
    · right
      rw [index_zero]
      have hv := h.away i hc hw
      exact ⟨rfl,away_signed s hv.1,
        (mem_signed (C.neg_enlarged a) s _).mp ⟨hv.2,.inr (.inr hv.1)⟩⟩


def First (L : Plan d J) (S : State d) (P : Set (Space d)) (a : ℝ)
    (Q : Fin J → Finset (Index d)) (t : Space d) (N : ℕ) (y : Space d)
    (j : Fin (J+1)) (s : Bool) (m : Index d) : Prop :=
  ∃ l ∈ (L.extended Q t).Λ j,
    SiteUse L a N Q t j s l (y + scaled N (index (s,m) l)) ∧
    y + scaled N (index (s,m) l) ∉ S.occupied P

theorem fallback (h : L.Valid C a b) (hb : b ≤ a) (hr : Reach C a S)
    (hw : Ready C a N L S Q t)
    (y : Space d) (j : Fin (J+1)) (s : Bool) (m : Index d)
    (hp : (s,m) ∈ (L.extended Q t).added N j y)
    (hn : ¬First L S P a Q t N y j s m) :
    ∃ i : Fin J, j = i.castSucc ∧ y + scaled N m ∈ L.exterior P i s := by
  cases j using Fin.lastCases
  · have hm : signed s (y + scaled N m) - t ∈ L.U (Fin.last J) := by
      rw [Steps.added,Plan.ext_last_layer] at hp
      simpa [Steps.undo,Plan.extended] using hp
    have hc : signed s (y + scaled N m) - t ∈ cube0 d a := by
      apply cube0_mono hb
      rw [← L.ext_start Q t h]
      apply L.ext_nested Q t h (Fin.zero_le (Fin.last J).castSucc)
      rwa [Plan.ext_U]
    exfalso
    refine hn ⟨0,by simp [Plan.extended],?_⟩
    rw [index_zero]
    refine ⟨.inr ⟨rfl,rfl,hc⟩,fun h => hw.final _ hc ?_⟩
    rw [sub_add_cancel]
    exact (mem_signed hr.symmetric _ _).mpr h
  · rename_i i
    have hm : signed s (y + scaled N m) - L.t i ∈ L.layer i := by
      simpa only [Steps.added,Set.mem_preimage,Steps.undo,Plan.ext_t,Plan.ext_layer] using hp
    have hu := window h y i s m hp
    have hv : signed s (y + scaled N m) ∈ L.V i := by
      apply (hw.test i _ hu).mpr
      intro l hl
      rw [← signed_at]
      apply (mem_signed hr.symmetric _ _).mpr
      by_contra he
      exact hn ⟨l,by rw [Plan.ext_Λ,Plan.mem_testList]; exact .inl hl,
        .inl ⟨i,rfl,hl,by rw [signed_at,add_sub_cancel_right]; exact hu⟩,he⟩
    have h' : ¬ (L.check i → signed s (y + scaled N m) ∈ P) := by
      intro hx
      apply hm.2
      rw [h.update,sub_add_cancel]
      exact ⟨hm.1,hv,hx⟩
    push Not at h'
    exact ⟨i,rfl,h'.1,hv,h'.2⟩

theorem private_tests (ha : 0 ≤ a) (h : L.Valid C a b) (hb : b ≤ a) (hr : Reach C a S)
    (hw : Ready C a N L S Q t) (y : Space d)
    (hy : ∀ m : Index d, ∀ i s k u, y + scaled N m ∈ L.exterior P i s →
      y + scaled N m ∈ L.exterior P k u → i = k ∧ s = u) :
    Private (L.extended Q t) (S.occupied P) N y := by
  classical
  refine ⟨fun p => First L S P a Q t N y p.val.1 p.val.2.1 p.val.2.2,?_⟩
  rintro ⟨⟨j,s,m⟩,hp⟩
  by_cases hn : First L S P a Q t N y j s m
  · obtain ⟨l,hl,hu,ho⟩ := hn
    refine ⟨l,hl,ho,?_⟩
    rintro ⟨⟨k,r,n⟩,hq⟩ _ u hv he
    change index (s,m) l = index (r,n) u at he
    rcases use h hb y k r n hq u hv with h₁ | h₂
    · rw [← he] at h₁
      obtain ⟨rfl,rfl,rfl⟩ := hw.unique _ _ _ _ _ _ _ hu h₁
      have hh : m = n := add_right_cancel he
      subst n; rfl
    · have hnot := away_not_test h₂.2.1
      rw [← he] at hnot
      exact (hnot (hw.hit _ _ _ _ hu).2).elim
  · obtain ⟨i,rfl,hi⟩ := fallback h hb hr hw y j s m hp hn
    have hc := (h.away i hi.1 hi.2.1.1).1
    have huz := away_not_test (away_signed s hc)
    refine ⟨0,by rw [Plan.ext_Λ,Plan.mem_testList]; exact .inr ⟨hi.1,rfl⟩,?_,?_⟩
    · rw [index_zero]
      rintro (h₁ | h₂)
      · exact hi.2.2 ((mem_signed B.sym s _).mpr h₁)
      · exact huz ((hr.inside ha).2 h₂)
    · rintro ⟨⟨k,r,n⟩,hq⟩ hh u hv he
      have hn' := hh.resolve_left hn
      obtain ⟨j,rfl,hj⟩ := fallback h hb hr hw y k r n hq hn'
      change index (s,m) 0 = index (r,n) u at he
      rw [index_zero] at he
      rcases use h hb y j.castSucc r n hq u hv with h₁ | h₂
      · rw [← he] at h₁
        exact (huz (hw.hit _ _ _ _ h₁).2).elim
      · obtain rfl := h₂.1
        rw [index_zero] at he
        subst n
        obtain ⟨rfl,rfl⟩ := hy m _ _ _ _ hi hj
        rfl

end Ready
end RieszBases.Cuts
