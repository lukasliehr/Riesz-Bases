module

public import RieszBases.Sufficiency.Enlargement.Rounding

@[expose] public section

/-!
# The nested positions for the Q sequence
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision.Decomposition

open Criterion Relations Cuts

variable {d N K : ℕ} {P : Set (Space d)} {B : Normal P} {ρ ε : ℝ} {D : Decomposition B ρ}

structure Positions (E : D.Enlarged K ε) (N : ℕ) (anchor : Space d) where
  t : Fin D.q → Space d
  m : Fin D.q → Index d
  last : t D.qLast = anchor
  next : ∀ i j : Fin D.q, i.val + 1 = j.val →
    t i + ((D.Q i).delta + scaled N (m i)) = t j
  nest : ∀ i j : Fin D.q, i.val + 1 = j.val →
    move (-((D.Q i).delta + scaled N (m i))) (E.piece j) ⊆ E.piece i
  reset : ‖t D.qLast + ((D.Q D.qLast).delta + scaled N (m D.qLast))‖ ≤ D.qDiam D.qLast

namespace Enlarged

variable (E : D.Enlarged K ε)

theorem positions (hd : 1 ≤ d) (anchor : Space d) :
    ∀ᶠ N in atTop, Nonempty (Positions E N anchor) := by
  classical
  have he : ∀ᶠ N in atTop, ∀ i : Fin D.q, ∃ m : Index d,
      (∀ j : Fin D.q, i.val + 1 = j.val →
        move (-((D.Q i).delta + scaled N m)) (E.piece j) ⊆ E.piece i) ∧
      (i = D.qLast → ‖anchor + ((D.Q i).delta + scaled N m)‖ ≤ D.qDiam D.qLast) := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i = D.qLast
    · subst i
      have hh : ∀ᶠ u in 𝓝 (-anchor), ‖anchor + u‖ ≤ D.qDiam D.qLast :=
        ((continuous_const.add continuous_id).norm.continuousAt.eventually_lt
          continuousAt_const (by simpa using D.qDiam_pos hd D.qLast)).mono fun _ hz => hz.le
      filter_upwards [round_coset (D.Q D.qLast).delta _ hh] with N hN
      obtain ⟨m,hm⟩ := hN
      exact ⟨m, fun j hj => by have := D.last_val; omega, fun _ => hm⟩
    · have hlt : i.val + 1 < D.q := by have := D.last_val; omega
      let j : Fin D.q := ⟨i.val + 1,hlt⟩
      obtain ⟨v,hv⟩ := E.freedom (j := j) (i := i) rfl
      have hneg : Tendsto Neg.neg (𝓝 (-v)) (𝓝 v) := by
        simpa using continuous_neg.tendsto (-v)
      filter_upwards [round_coset (D.Q i).delta (-v) (hneg.eventually hv)] with N hN
      obtain ⟨m,hm⟩ := hN
      refine ⟨m, ?_, fun h' => (h h').elim⟩
      intro k hk
      have : k = j := Fin.ext hk.symm
      rwa [this]
  filter_upwards [he] with N hN
  choose m hm hr using hN
  let u (i : Fin D.q) := (D.Q i).delta + scaled N (m i)
  let t := backward (anchor + u D.qLast) u
  have ht : t D.qLast = anchor := add_right_cancel (backward_last _ _ D.last_val)
  refine ⟨t,m,ht,fun _ _ h => backward_next _ _ h,hm,?_⟩
  rw [ht]
  exact hr _ rfl

end Enlarged
