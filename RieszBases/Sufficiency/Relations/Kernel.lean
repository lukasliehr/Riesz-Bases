module

public import RieszBases.Sufficiency.Relations.Eliminate
public import RieszBases.Sufficiency.Relations.Independence
public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# The kernel of restriction to a generic system of monomials

Theorem `Parameters.kernel_of_free` implements the elimination argument
of Proposition 3.1, Step 4. We work in an arbitrary extension field in
which the last d-2 variables are algebraically independent. The application
is the fraction field of the quotient by the differential ideal.
-/

open AddMonoidAlgebra IntermediateField

namespace RieszBases.Relations

variable {F K ι I τ : Type} [Field F] [CharZero F] [Field K] [CharZero K]
  [Algebra F K] [DecidableEq ι] [Fintype ι] [Fintype I]

omit [CharZero F] [CharZero K] [DecidableEq ι] [Fintype ι] in
theorem eval_scalar (φ : Laurent F ι →ₐ[F] K) (c : F) :
    φ (single 0 c) = algebraMap F K c := φ.commutes c

omit [CharZero F] in
theorem eval_monomial_mem (φ : Laurent F ι →ₐ[F] K) (B : IntermediateField ℚ K)
    (hz : ∀ i, coords φ i ∈ B) (m : Lattice ι) : φ (single m 1) ∈ B := by
  have hh (n : ι →₀ ℕ) : φ (single (exponent id n) 1) ∈ B := by
    rw [single_exponent,map_prod]
    exact B.prod_mem fun i _ => by rw [map_pow]; exact pow_mem (hz i) _
  obtain ⟨b,t,ht⟩ := shift_exponents ({m} : Finset _)
  have he : φ (single m 1) = φ (single (exponent id (t m)) 1) / φ (single (exponent id b) 1) := by
    have hu := (single_one_unit F (exponent id b)).map φ
    rw [ht m (Finset.mem_singleton_self _),eq_div_iff hu.ne_zero,← map_mul,single_mul_single,
      mul_one,add_comm]
  rw [he]
  exact div_mem (hh _) (hh _)

variable {α β : I → F} {v : I → Lattice ι} {j : I} {r : ι}

omit [Fintype ι] in
/-- Removing the j-th parameter leaves an explicit remainder. -/
theorem split_poly [DecidableEq I] (α : I → F) (hv : v j = axis r) :
    poly α v = (∑ i ∈ Finset.univ.erase j, (single (v i) (α i) - single 0 (α i))) +
      axisFactor F r * single 0 (α j) := by
  rw [poly_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),hv,axisFactor,sub_mul,
    single_mul_single,add_zero,one_mul,one_mul]

/-- Recover a missing coefficient from its relation after inverting zᵣ - 1. -/
theorem recover_parameter (φ : Laurent F ι →ₐ[F] K) (B : IntermediateField ℚ K)
    (hz : ∀ i, coords φ i ∈ B) (hr : coords φ r ≠ 1) (hv : v j = axis r)
    (hp : φ (poly α v) = 0)
    (ha : ∀ i, i ≠ j → algebraMap F K (α i) ∈ B) :
    ∀ i, algebraMap F K (α i) ∈ B := by
  classical
  intro i
  by_cases h : i = j
  · subst i
    let T := ∑ i ∈ Finset.univ.erase j, (single (v i) (α i) - single 0 (α i))
    have ht : φ T ∈ B := by
      unfold T
      rw [map_sum]
      apply B.sum_mem
      intro i hi
      have hm := ha _ (Finset.mem_erase.mp hi).1
      rw [map_sub,eval_scalar,show single (v i) (α i) =
        single (v i) 1 * single 0 (α i) by rw [single_mul_single,add_zero,one_mul],
        map_mul,eval_scalar]
      exact sub_mem (mul_mem (eval_monomial_mem φ B hz _) hm) hm
    have hd : φ (axisFactor F r) = coords φ r - 1 := by rw [axisFactor,map_sub,map_one]; rfl
    rw [split_poly α hv,map_add,map_mul,eval_scalar,hd] at hp
    have he : algebraMap F K (α j) = -φ T / (coords φ r - 1) := by
      rw [eq_div_iff (sub_ne_zero.mpr hr),mul_comm,eq_neg_iff_add_eq_zero,add_comm]
      exact hp
    rw [he]
    exact div_mem (neg_mem ht) (sub_mem (hz _) (one_mem _))
  exact ha _ h

omit [Fintype ι] in
theorem reduce_parameter (B : Subalgebra ℚ K) (q : Laurent F ι)
    (hv : v j = axis r) (ha : ∀ i, i ≠ j → algebraMap F K (α i) ∈ B)
    (i : I) :
    Reduces (overRing (Lattice ι) (algebraMap F K) B) (axisFactor F r) (poly α v) q
      (single 0 (α i)) := by
  classical
  by_cases hi : i = j
  · subst i
    let T := ∑ i ∈ Finset.univ.erase j, (single (v i) (α i) - single 0 (α i))
    have hT : T ∈ overRing (Lattice ι) (algebraMap F K) B := by
      apply Subring.sum_mem
      intro i h
      have hi := ha i (Finset.mem_erase.mp h).1
      exact sub_mem (single_over hi _) (single_over hi _)
    refine ⟨1,1,0,-T,neg_mem hT,?_⟩
    rw [split_poly α hv,pow_one,mul_one,mul_zero,add_zero]
    unfold T
    ring
  exact reduces_of_mem _ _ _ (single_over (ha i hi) _)

theorem Reduces.swap {A : Type*} [CommRing A] {B : Subring A} {d p q f : A}
    (h : Reduces B d p q f) : Reduces B d q p f := by
  obtain ⟨n,U,V,r,hr,he⟩ := h
  exact ⟨n,V,U,r,hr,he.trans (by rw [add_comm (p*U)])⟩

/-- Only independence of the free coordinates over the coefficient field
and vanishing of the two relations are required. -/
theorem Parameters.kernel_of_free [Fintype τ] (H : Parameters α β)
    (φ : Laurent F ι →ₐ[F] K) (hp : φ (poly α v) = 0) (hq : φ (poly β v) = 0)
    (e : τ → ι) (hcard : Fintype.card ι = Fintype.card τ + 2)
    (hfree : AlgebraicIndependent F (coords φ ∘ e)) (s : τ) (hv : v j = axis (e s))
    (hreg : RegularPair (restrictAxis F (e s) (poly α v)) (restrictAxis F (e s) (poly β v)))
    (f : Laurent F ι) (hf : φ f = 0) :
    ∃ U V, f = poly α v * U + poly β v * V := by
  classical
  let J := {i : I // i ≠ j}
  let y : J ⊕ J → K := Sum.elim (fun i : J => algebraMap F K (α i))
    (fun i : J => algebraMap F K (β i))
  let T := adjoin ℚ (Set.range (Sum.elim (coords φ) y))
  have hz (i : ι) : coords φ i ∈ T := subset_adjoin _ _ ⟨Sum.inl i,rfl⟩
  have hy (i) : y i ∈ T := subset_adjoin _ _ ⟨Sum.inr i,rfl⟩
  have hne : coords φ (e s) ≠ 1 := by
    intro he
    have ht := hfree.transcendental s
    rw [Function.comp_apply,he] at ht
    exact ht isAlgebraic_one
  have ha := recover_parameter φ T hz hne hv hp fun i hi => hy (Sum.inl ⟨i,hi⟩)
  have hb := recover_parameter φ T hz hne hv hq fun i hi => hy (Sum.inr ⟨i,hi⟩)
  have hgen : ∀ i, algebraMap F K (Sum.elim α β i) ∈ T := by
    rintro (i|i)
    · exact ha i
    · exact hb i
  have hj : Fintype.card J + 1 = Fintype.card I := by
    have hc := Fintype.card_subtype_compl (fun i : I => i = j)
    have h1 : Fintype.card {i : I // i = j} = 1 := by simp
    rw [h1] at hc
    change Fintype.card J = _ at hc
    have hi := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨j⟩)
    omega
  let B := Algebra.adjoin ℚ (Set.range y)
  have hi : AlgebraicIndependent B (coords φ) := by
    apply exchange_over_field (y := y) H.independent hfree hgen (fun t => hz (e t))
    rw [Fintype.card_sum,Fintype.card_sum]
    omega
  have hmem (i) : y i ∈ B := Algebra.subset_adjoin (Set.mem_range_self _)
  refine eliminate_coefficients H.generates φ B hi _ _ hp hq _ hreg ?_ f hf
  rintro _ ⟨i|i,rfl⟩
  · exact reduce_parameter B _ hv (fun t ht => hmem (Sum.inl ⟨t,ht⟩)) i
  · exact (reduce_parameter B _ hv (fun t ht => hmem (Sum.inr ⟨t,ht⟩)) i).swap

end RieszBases.Relations
