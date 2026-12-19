module

public import RieszBases.Sufficiency.Relations.Axis
public import RieszBases.Sufficiency.Relations.Shrink
public import RieszBases.Sufficiency.Directions
public import RieszBases.Box

@[expose] public section

/-!
# Input to the analytic folding criterion

The patch is a set of real frequencies. The sampling hypothesis is
simultaneous nonvanishing for finitely many Laurent polynomials.
-/
open Set MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace RieszBases.Criterion

open Relations

variable {d : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Index (d : ℕ) := Fin d → ℤ
abbrev Poly (d : ℕ) := Laurent ℂ (Fin d)

def scaled (N : ℕ) (m : Index d) : Space d := (N : ℝ)⁻¹ • intVec m

def fibre (N : ℕ) (D : Set (Space d)) (y : Space d) : Set (Index d) :=
  {m | y + scaled N m ∈ D}

def cube (N d : ℕ) : Set (Space d) :=
  {x | ∀ i, 0 ≤ x i ∧ x i < 1 / (N : ℝ)}

def eval (N : ℕ) (f : Poly d) (x : Space d) : ℂ :=
  ∑ m ∈ f.coeff.support, f.coeff m * conj (e (scaled N m) x)

def derivative (N : ℕ) (f : Poly d) (x v : Space d) : ℂ :=
  ∑ m ∈ f.coeff.support,
    f.coeff m * conj (Multiscale.phase v (scaled N m) * e (scaled N m) x)

/-- A pair of Laurent relations on the frequency patch. The support
conditions ensure both kernel generators stay inside P. -/
structure Patch (N : ℕ) (P A Z : Set (Space d)) where
  locus : Set (Space d)
  p : Poly d
  q : Poly d
  zero : ∀ x ∈ locus, eval N p x = 0 ∧ eval N q x = 0
  surj : ∀ x ∈ locus, ∀ z : ℂ, ∃ v, derivative N p x v = z ∧ derivative N q x v = conj z
  supportP : ∀ m ∈ p.coeff.support, ∀ a ∈ A, a + scaled N m ∈ P
  supportQ : ∀ m ∈ q.coeff.support, ∀ a ∈ A, a + scaled N m ∈ P
  kernel : ∀ y : Space d, ∀ f : Poly d, Supported (fibre N Z y) f →
    (∀ x ∈ locus, eval N f x = 0) →
    ∃! UV : Poly d × Poly d, Supported (fibre N A y) UV.1 ∧ Supported (fibre N A y) UV.2 ∧
      f = p * UV.1 + q * UV.2
  joint : ∀ s : Finset (Poly d), (∀ f ∈ s, ∃ x ∈ locus, eval N f x ≠ 0) →
    ∃ x ∈ locus, ∀ f ∈ s, eval N f x ≠ 0

end RieszBases.Criterion
