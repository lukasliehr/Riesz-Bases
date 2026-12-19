module

public import RieszBases.Sufficiency.Criterion.Patch
public import RieszBases.Sufficiency.Folding.Rectangular

@[expose] public section

/-!
# Admissible lists for the folding criterion

An added column over y has index (s,m). The physical point before
translation is x = ±(y + m/N) − t. Thus the exponents in the column
are m ± ℓ without a second reduction modulo the lattice. The sign
`true` is positive.
-/
open Set MeasureTheory Module
open scoped ComplexConjugate

noncomputable section
namespace RieszBases.Criterion

variable {N d J : ℕ} {P A Z : Set (Space d)}

def signed {G : Type*} [Neg G] (s : Bool) (x : G) : G := if s then x else -x

structure Steps (d J : ℕ) where
  U : Fin (J+1) → Set (Space d)
  t : Fin J → Space d
  Λ : Fin J → Finset (Index d)

namespace Steps

variable (R : Steps d J) (H : Patch N P A Z)

def layer (j : Fin J) := R.U j.castSucc \ R.U j.succ

def undo (N : ℕ) (j : Fin J) (y : Space d) (i : Bool × Index d) :=
  signed i.1 (y + scaled N i.2) - R.t j

def added (N : ℕ) (j : Fin J) (y : Space d) : Set (Bool × Index d) :=
  R.undo N j y ⁻¹' R.layer j

def mono (H : Patch N P A Z) (m : Index d) (x : H.locus) : ℂ :=
  conj (e (scaled N m) x)

def column (j : Fin J) (i : Bool × Index d) : H.locus → ℂ :=
  ∑ l ∈ R.Λ j, mono H (i.2 + signed i.1 l)

def initial (H : Patch N P A Z) (y : Space d) : Submodule ℂ (H.locus → ℂ) :=
  Submodule.span ℂ (mono H '' fibre N P y)

def previous (j : Fin (J+1)) (y : Space d) : Submodule ℂ (H.locus → ℂ) :=
  initial H y ⊔ Submodule.span ℂ {f | ∃ k : Fin J, k.succ ≤ j ∧
    ∃ i ∈ R.added N k y, R.column H k i = f}

def height (N : ℕ) (P A : Set (Space d)) (y : Space d) : ℤ :=
  ((fibre N P y).ncard : ℤ) - 2 * (fibre N A y).ncard +
    ∑ j : Fin J, ((R.added N j y).ncard : ℤ)

/-- The simultaneous condition is equivalent to separate a.e.
conditions since the list is finite. -/
structure Admissible : Prop where
  start : R.U 0 = A
  finish : R.U (Fin.last J) = ∅
  nested : Antitone R.U
  measurable : ∀ j, MeasurableSet (R.U j)
  independent : ∀ j : Fin J, ∀ᵐ y ∂volume.restrict (cube N d),
    LinearIndependent ℂ (fun i : R.added N j y =>
      (R.previous H j.castSucc y).mkQ (R.column H j i))
  remains : ∀ j : Fin J, ∀ᵐ y ∂volume.restrict (cube N d),
    ∀ i, R.undo N j y i ∈ R.U j.succ → R.column H j i ∈ R.previous H j.castSucc y

/-- Grid condition on the counting function, stated directly on the
fundamental cell, up to a single null exceptional set. -/
def RectangularHeight (N : ℕ) (P A : Set (Space d)) : Prop :=
  ∃ (g : Fin d → Finset ℝ) (r : Space d → ℤ),
    (∀ x y, (∀ i, ∀ a ∈ g i, a ≤ x i ↔ a ≤ y i) → r x = r y) ∧
    R.height N P A =ᵐ[volume.restrict (cube N d)] r

end Steps
end RieszBases.Criterion
