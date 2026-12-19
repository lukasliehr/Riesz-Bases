module

public import RieszBases.Sufficiency.Cuts.Carry

@[expose] public section

/-!
# Families with private tests

A translation test outside the occupied set has a private exterior
exponent. For a failed oblique test, privacy is required only among
columns that pass all the coordinate tests.
-/
open Set MeasureTheory Filter Module

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d J K : ℕ} {a η : ℝ} {P A Z : Set (Space d)}
    {B : Normal P} {C : Centers B η} {S : State d}

namespace Script

def slot (R : Steps d K) (N : ℕ) (y : Space d) :=
  {p : Fin K × Bool × Index d | p.2 ∈ R.added N p.1 y}

def index (i : Bool × Index d) (l : Index d) := i.2 + signed i.1 l

def Private (R : Steps d K) (O : Set (Space d)) (N : ℕ) (y : Space d) : Prop :=
  ∃ first : slot R N y → Prop,
    ∀ p : slot R N y, ∃ l ∈ R.Λ p.val.1,
      y + scaled N (index p.val.2 l) ∉ O ∧
      ∀ q : slot R N y, (first p ∨ ¬first q) → ∀ r ∈ R.Λ q.val.1,
        index p.val.2 l = index q.val.2 r → p = q

theorem index_inj (i : Bool × Index d) : Function.Injective (index i) := by
  intro l r e
  have h := add_left_cancel e
  exact (signed_involutive i.1 l).symm.trans ((congrArg (signed i.1) h).trans
    (signed_involutive i.1 r))

theorem independent (R : Steps d K) (H : Patch N P A Z) (S : State d)
    (hZ : S.occupied P ⊆ Z) (y : Space d)
    (h : Private R (S.occupied P) N y)
    (hin : ∀ p : slot R N y, ∀ l ∈ R.Λ p.val.1, y + scaled N (index p.val.2 l) ∈ Z) :
    ∀ j, LinearIndependent ℂ (fun i : R.added N j y =>
      (past R H (S.occupied P) j y).mkQ (R.column H j i)) := by
  classical
  obtain ⟨first,hfirst⟩ := h
  let v := fun p : slot R N y => R.column H p.val.1 p.val.2
  have hi : LinearIndependent ℂ (fun p => (occupiedSpan H (S.occupied P) y).mkQ (v p)) := by
    refine quotient_independent _ _ first fun p => ?_
    obtain ⟨l,hl,ho,hq⟩ := hfirst p
    obtain ⟨ℓ,hℓ,he⟩ := private_exponent H Set.subset_union_left hZ y _ ⟨hin p _ hl,ho⟩
    refine ⟨ℓ,hℓ,?_,?_⟩
    · change ℓ (∑ r ∈ R.Λ p.val.1, Steps.mono H (index p.val.2 r)) ≠ 0
      rw [map_sum,Finset.sum_eq_single_of_mem l hl,he _ (hin p l hl),ite_eq_left rfl]
      · exact one_ne_zero
      · intro r hr hr'
        rw [he _ (hin p r hr)]
        exact ite_eq_right (fun h => hr' (index_inj _ h).symm)
    · intro q hne hq'
      change ℓ (∑ r ∈ R.Λ q.val.1, Steps.mono H (index q.val.2 r)) = 0
      rw [map_sum]
      exact Finset.sum_eq_zero fun r hr => (he _ (hin q r hr)).trans
        (ite_eq_right fun e => hne (hq q hq' r hr e))
  intro j
  let g : R.added N j y → slot R N y := fun i => ⟨(j,i.val),i.property⟩
  refine quotient_sublist v hi g (fun _ _ h => Subtype.ext (congrArg
    (fun p : slot R N y => p.val.2) h)) (sup_le_sup_left ?_ _)
  apply Submodule.span_mono
  rintro _ ⟨k,hk,i,hi,rfl⟩
  let p : slot R N y := ⟨(k,i),hi⟩
  refine ⟨p,?_,rfl⟩
  rintro ⟨r,he⟩
  exact hk.ne' (congrArg (fun q : slot R N y => q.val.1) he)

end Script
end RieszBases.Cuts
