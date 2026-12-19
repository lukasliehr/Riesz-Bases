module

public import RieszBases.Sufficiency.Relations.AlgebraicPatch
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.RingTheory.Algebraic.Cardinality

@[expose] public section

/-!
# Choosing coefficient pairs related by conjugation

There is no need to approximate a specific trigonometric polynomial:
`Parameters.transverse_minor` detects nonsingularity at the identity
from algebraic independence alone. To avoid a base change to ℚ(i), we
code independent real numbers as the real part and the signed square
of the imaginary part, recoverable over ℚ from z and its conjugate.
-/

open Cardinal IntermediateField
open scoped ComplexConjugate

namespace RieszBases.Relations

theorem independent_reals (I : Type) [Countable I] :
    ∃ x : I → ℝ, AlgebraicIndependent ℚ x := by
  obtain ⟨J,y,hy⟩ := exists_isTranscendenceBasis' ℚ ℝ
  have hj : Infinite J := by
    refine ⟨fun h => ?_⟩
    let B := Algebra.adjoin ℚ (Set.range y)
    have hmv : Countable (MvPolynomial J ℚ) :=
      (AddMonoidAlgebra.coeff_injective (R := ℚ) (M := J →₀ ℕ)).countable
    have hcount : Countable B := hy.1.aevalEquiv.symm.injective.countable
    have ha : Algebra.IsAlgebraic B ℝ := hy.isAlgebraic
    have hle := (Algebra.IsAlgebraic.cardinalMk_le_max B ℝ).trans
      (max_le (mk_le_aleph0 (α := B)) le_rfl)
    exact (aleph0_lt_mk (α := ℝ)).not_ge hle
  obtain ⟨u,hu⟩ := Countable.exists_injective_nat I
  exact ⟨_,hy.1.comp (Infinite.natEmbedding J ∘ u) ((Infinite.natEmbedding J).injective.comp hu)⟩

private noncomputable def encode (a b : ℝ) : ℂ :=
  a + (Real.sqrt |b| : ℂ) * Complex.I

private theorem recover_reals (B : IntermediateField ℚ ℂ) (a b : ℝ)
    (hx : encode a b ∈ B) (hy : conj (encode a b) ∈ B) : (a : ℂ) ∈ B ∧ (b : ℂ) ∈ B := by
  have h2 : (2 : ℂ) ∈ B := by simp
  have he : (encode a b + conj (encode a b)) / 2 = (a : ℂ) := by
    simp only [encode,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have hd : (encode a b - conj (encode a b)) / 2 = (Real.sqrt |b| : ℂ) * Complex.I := by
    simp only [encode,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  refine ⟨he ▸ div_mem (add_mem hx hy) h2, ?_⟩
  have h := div_mem (sub_mem hx hy) h2
  rw [hd] at h
  have hh := pow_mem h 2
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _), mul_neg_one] at hh
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb] at hh
    simpa using neg_mem hh
  · simpa [abs_of_nonpos hb] using hh

theorem independent_conjugates (I : Type) [Fintype I] (r : I → I) (hr : Function.Involutive r) :
    ∃ α : I → ℂ, AlgebraicIndependent ℚ (Sum.elim α (fun i => conj (α (r i)))) := by
  obtain ⟨x,hx⟩ := independent_reals (I ⊕ I)
  let α := fun i : I => encode (x (.inl i)) (x (.inr i))
  let y := Sum.elim α (fun i => conj (α (r i)))
  let B := adjoin ℚ (Set.range y)
  have he (i) : (x (.inl i) : ℂ) ∈ B ∧ (x (.inr i) : ℂ) ∈ B := by
    apply recover_reals
    · exact subset_adjoin _ _ ⟨Sum.inl i,rfl⟩
    · change conj (α i) ∈ B
      exact subset_adjoin _ _ ⟨Sum.inr (r i),by simp [y,hr i]⟩
  have hx' := hx.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective
  refine ⟨α, exchange_generators (y := y) hx' ?_ le_rfl⟩
  rintro (i|i)
  · exact (he i).1
  · exact (he i).2

variable {ι I : Type} [DecidableEq ι] [Fintype I]

/-- Reflection of exponents and conjugation of coefficients. -/
def Reflected {F : Type} [Field F] [CharZero F] [Algebra F ℂ] (S : System F ι I) : Prop :=
  ∀ i j, S.v j = -S.v i → algebraMap F ℂ (S.β j) = conj (algebraMap F ℂ (S.α i))

theorem exists_system (v : I → Lattice ι) (hv : Function.Injective v) (hn : ∀ i, v i ≠ 0)
    (hs : ∀ i, ∃ j, v j = -v i) (ha : ∀ k, ∃ i, v i = axis k)
    (k l r : ι) (hkl : k ≠ l) (hkr : k ≠ r) (hlr : l ≠ r) :
    ∃ (F : IntermediateField ℚ ℂ) (S : System F ι I), S.v = v ∧ Reflected S := by
  choose ρ hρ using hs
  have hinv : Function.Involutive ρ := by
    intro i
    exact hv (by rw [hρ,hρ,neg_neg])
  choose σ hσ using ha
  obtain ⟨α,hα⟩ := independent_conjugates I ρ hinv
  let β := fun i => conj (α (ρ i))
  let x := Sum.elim α β
  let F := adjoin ℚ (Set.range x)
  let a : I → F := fun i => ⟨α i,subset_adjoin _ _ ⟨Sum.inl i,rfl⟩⟩
  let b : I → F := fun i => ⟨β i,subset_adjoin _ _ ⟨Sum.inr i,rfl⟩⟩
  have hcomp : F.val ∘ Sum.elim a b = x := by funext i; cases i <;> rfl
  have hgen : Parameters a b := by
    constructor
    · apply AlgebraicIndependent.of_comp F.val
      rw [hcomp]
      exact hα
    · apply lift_injective F
      rw [lift_adjoin,lift_top,← Set.range_comp]
      change adjoin ℚ (Set.range (F.val ∘ Sum.elim a b)) = _
      rw [hcomp]
  let S : System F ι I :=
    ⟨a,b,hgen,v,hv,hn,σ,ρ ∘ σ,hσ,fun i => (hρ _).trans (congrArg Neg.neg (hσ i)),
      k,l,r,hkl,hkr,hlr⟩
  refine ⟨F,S,rfl,?_⟩
  intro i j hj
  change v j = -v i at hj
  change conj (α (ρ j)) = conj (α i)
  rw [hv (show v (ρ j) = v i by rw [hρ,hj,neg_neg])]

end RieszBases.Relations
