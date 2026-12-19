module

public import RieszBases.Sufficiency.Relations.Generic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-!
# Laurent monomials and algebraic independence

A lattice polynomial with support in the free coordinate lattice can be
tested by an ordinary multivariate polynomial. Conversely, after a common
monomial shift, ordinary algebraic independence detects all Laurent relations.
-/

open AddMonoidAlgebra

namespace RieszBases.Relations

variable {F K ι τ : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq ι]

/-- Images of the d Laurent variables. -/
noncomputable def coords (φ : Laurent F ι →ₐ[F] K) (i : ι) : K := φ (single (axis i) 1)

variable [Fintype τ]

def exponent (e : τ → ι) (m : τ →₀ ℕ) : Lattice ι :=
  ∑ j, m j • axis (e j)

theorem exponent_apply {e : τ → ι} (he : Function.Injective e) (m : τ →₀ ℕ) (j : τ) :
    exponent e m (e j) = (m j : ℤ) := by
  classical
  rw [exponent, Finset.sum_apply]
  simp [Pi.smul_apply, axis_apply, he.eq_iff]

theorem exponent_other {e : τ → ι} {i : ι} (hi : ∀ j, i ≠ e j) (m : τ →₀ ℕ) :
    exponent e m i = 0 := by
  rw [exponent,Finset.sum_apply]
  simp [Pi.smul_apply, axis_apply, hi]

theorem exponent_injective {e : τ → ι} (he : Function.Injective e) :
    Function.Injective (exponent e) := by
  intro m n h
  refine Finsupp.ext fun j => ?_
  have h1 := congrFun h (e j)
  rw [exponent_apply he, exponent_apply he] at h1
  exact_mod_cast h1

theorem single_exponent (e : τ → ι) (m : τ →₀ ℕ) :
    (single (exponent e m) (1 : F)) = ∏ j, (single (axis (e j)) (1 : F)) ^ m j := by
  simp only [single_pow, one_pow, prod_single, Finset.prod_const_one, exponent]

theorem eval_monomial (e : τ → ι) (m : τ →₀ ℕ) (c : F) :
    MvPolynomial.aeval (fun j => (single (axis (e j)) 1 : Laurent F ι))
      (MvPolynomial.monomial m c) = single (exponent e m) c := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← single_exponent]
  change single 0 c * single _ (1 : F) = _
  rw [single_mul_single,zero_add,mul_one]

/-- Injectivity on polynomials supported on a sublattice yields algebraic
independence of the images of its variables. -/
theorem independent_of_free_support (φ : Laurent F ι →ₐ[F] K) {e : τ → ι}
    (he : Function.Injective e) {S : Set (Lattice ι)}
    (hs : ∀ m : τ →₀ ℕ, exponent e m ∈ S)
    (hinj : ∀ U, Supported S U → φ U = 0 → U = 0) :
    AlgebraicIndependent F (coords φ ∘ e) := by
  classical
  let G := MvPolynomial.aeval (R := F) (fun j => (single (axis (e j)) 1 : Laurent F ι))
  have hg (P : MvPolynomial τ F) :
      Supported S (G P) ∧ ∀ m, (G P).coeff (exponent e m) = P.coeff m := by
    induction P using MvPolynomial.induction_on' with
    | monomial n c =>
      unfold G
      rw [eval_monomial]
      constructor
      · intro l hl
        by_cases h : exponent e n = l
        · exact h ▸ hs n
        · simp [Finsupp.mem_support_iff,h] at hl
      · intro m
        rw [coeff_single, Finsupp.single_apply, MvPolynomial.coeff_monomial,
          (exponent_injective he).eq_iff]
        split <;> simp_all
    | add p q hp hq =>
      rw [map_add]
      refine ⟨hp.1.add hq.1,fun m => ?_⟩
      rw [coeff_add, Finsupp.add_apply,hp.2,hq.2,coeff_add,Finsupp.add_apply]
  have hcomp : φ.comp G = MvPolynomial.aeval (coords φ ∘ e) := by
    ext j
    simp [G,coords]
  apply algebraicIndependent_iff.mpr
  intro P hp
  rw [← hcomp, AlgHom.comp_apply] at hp
  have hz := hinj _ (hg P).1 hp
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  rw [← (hg P).2, hz, coeff_zero, Finsupp.zero_apply, coeff_zero, Finsupp.zero_apply]

variable [Fintype ι]

/-- Clear all negative exponents in a finite set at once. -/
theorem shift_exponents (s : Finset (Lattice ι)) :
    ∃ (b : ι →₀ ℕ) (m : Lattice ι → ι →₀ ℕ),
      ∀ i ∈ s, exponent id (m i) = exponent id b + i := by
  let b := Finsupp.equivFunOnFinite.symm (fun j : ι => s.sup fun i => (-i j).toNat)
  let m := fun i : Lattice ι => Finsupp.equivFunOnFinite.symm
    (fun j => ((b j : ℤ) + i j).toNat)
  refine ⟨b,m,fun i hi => ?_⟩
  funext j
  have ht (a : ι →₀ ℕ) : exponent id a j = (a j : ℤ) := exponent_apply Function.injective_id a j
  rw [ht, Pi.add_apply,ht]
  have hle : (-i j).toNat ≤ b j := Finset.le_sup (f := fun i => (-i j).toNat) hi
  change (((b j : ℤ) + i j).toNat : ℤ) = _
  omega

variable {R : Type*} [CommRing R] [Algebra R K]

theorem eval_coords (φ : Laurent F ι →ₐ[F] K) (m : ι →₀ ℕ) (c : R) :
    MvPolynomial.aeval (coords φ) (MvPolynomial.monomial m c) =
      algebraMap R K c * φ (single (exponent id m) 1) := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    single_exponent, map_prod]
  simp only [map_pow, id_eq, coords]

/-- A Laurent relation with coefficients in a subalgebra and algebraically
independent arguments must vanish coefficient by coefficient. -/
theorem injective_over [CharZero K] (φ : Laurent F ι →ₐ[F] K) {B : Subalgebra ℚ K}
    (hi : AlgebraicIndependent B (coords φ))
    (P : Laurent F ι) (hc : ∀ i, algebraMap F K (P.coeff i) ∈ B) (hp : φ P = 0) :
    P = 0 := by
  classical
  obtain ⟨b,m,hm⟩ := shift_exponents P.coeff.support
  let c : Lattice ι → B := fun i => ⟨_,hc i⟩
  let Q : MvPolynomial ι B := ∑ i ∈ P.coeff.support, MvPolynomial.monomial (m i) (c i)
  have he : MvPolynomial.aeval (coords φ) Q = 0 := by
    have hs : P = ∑ i ∈ P.coeff.support, single i (P.coeff i) := (sum_coeff_single P).symm
    have hs' := congrArg φ hs
    rw [map_sum] at hs'
    unfold Q
    rw [map_sum]
    calc
      _ = ∑ i ∈ P.coeff.support, φ (single (exponent id b) 1) * φ (single i (P.coeff i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [eval_coords,hm i hi,← map_mul,single_mul_single,one_mul]
        change algebraMap F K (P.coeff i) * φ (single _ 1) = _
        rw [← φ.commutes, ← map_mul]
        change φ (single 0 _ * _) = _
        rw [single_mul_single,zero_add,mul_one]
        rfl
      _ = 0 := by rw [← Finset.mul_sum, ← hs', hp, mul_zero]
  have hQ := hi.eq_zero_of_aeval_eq_zero Q he
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [coeff_zero, Finsupp.zero_apply]
  by_contra hn
  have hsi := Finsupp.mem_support_iff.mpr hn
  have hq := congrArg (fun P : MvPolynomial ι B => P.coeff (m i)) hQ
  change Q.coeff (m i) = 0 at hq
  unfold Q at hq
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem i hsi] at hq
  · rw [MvPolynomial.coeff_monomial,ite_eq_left rfl] at hq
    have hz : algebraMap F K (P.coeff i) = 0 := congrArg Subtype.val hq
    exact hn ((algebraMap F K).injective (hz.trans (map_zero _).symm))
  · intro j hj hji
    have hne : m j ≠ m i := by
      intro heq
      have hh := congrArg (exponent id) heq
      rw [hm j hj,hm i hsi] at hh
      exact hji (add_left_cancel hh)
    rw [MvPolynomial.coeff_monomial,ite_eq_right hne]

end RieszBases.Relations
