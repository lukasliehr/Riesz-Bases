module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An algebraic substitute for germs on the zero locus

Let D be an additive derivation tangent to the zero locus and ε evaluation
at the base point. The elements annihilated by ε ∘ D^[n] for all n form
a prime ideal in characteristic zero. In particular finitely many functions
which are not flat at the base point have a simultaneous nonvanishing point
on any patch whose vanishing ideal is D-stable.
-/

open Finset

namespace RieszBases.Relations

variable {A K : Type*} [CommRing A] [CommRing K]

/-- Additive derivation, with the constants left unspecified. -/
structure Differential (A : Type*) [CommRing A] extends A →+ A where
  product : ∀ a b, toAddMonoidHom (a*b) = a * toAddMonoidHom b + toAddMonoidHom a * b

namespace Differential

variable (D : Differential A)

instance : CoeFun (Differential A) (fun _ => A → A) := ⟨fun d => d.toAddMonoidHom⟩

@[simp] theorem zero : D 0 = 0 := map_zero D.toAddMonoidHom

theorem add (x y : A) : D (x+y) = D x + D y := map_add D.toAddMonoidHom x y

theorem mul (x y : A) : D (x*y) = x * D y + D x * y := D.product x y

theorem iterate_mul (a b : A) (n : ℕ) :
    D^[n] (a*b) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 • (D^[ij.1] a * D^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => D^[i] a * D^[j] b) n,
      Function.iterate_succ_apply', ih]
    simp only [map_sum, map_nsmul, D.product, smul_add, sum_add_distrib,
      Function.iterate_succ_apply']
    congr 1
    refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm]

theorem iterate_add (a b : A) (n : ℕ) : D^[n] (a+b) = D^[n] a + D^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, D.add]

variable (ε : A →+* K)

/-- The ideal of elements whose derivatives of all orders evaluate to zero. -/
def flat : Ideal A where
  carrier := {a | ∀ n : ℕ, ε (D^[n] a) = 0}
  zero_mem' := by
    intro n
    rw [Function.iterate_fixed D.zero, map_zero]
  add_mem' := by
    intro a b ha hb n
    rw [D.iterate_add, map_add, ha n, hb n, zero_add]
  smul_mem' := by
    intro a b hb n
    rw [smul_eq_mul, D.iterate_mul, map_sum]
    exact Finset.sum_eq_zero fun ij _ => by rw [map_nsmul, map_mul, hb ij.2, mul_zero, smul_zero]

theorem mem_flat {a : A} : a ∈ D.flat ε ↔ ∀ n : ℕ, ε (D^[n] a) = 0 := Iff.rfl

theorem eval_eq_zero {a : A} (ha : a ∈ D.flat ε) : ε a = 0 :=
  (D.mem_flat ε).mp ha 0

theorem stable {a : A} (ha : a ∈ D.flat ε) : D a ∈ D.flat ε :=
  (D.mem_flat ε).mpr fun n => by
    rw [← Function.iterate_succ_apply]
    exact (D.mem_flat ε).mp ha _

theorem mem_of_stable {P : A → Prop} (hp : ∀ x, P x → P (D x))
    (he : ∀ x, P x → ε x = 0) {a : A} (ha : P a) : a ∈ D.flat ε := by
  apply (D.mem_flat ε).mpr
  intro n
  apply he
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact hp _ ih

theorem mem_of_zero {a : A} (ha : ε a = 0) (hd : D a = 0) : a ∈ D.flat ε := by
  apply (D.mem_flat ε).mpr
  rintro (_|n)
  · exact ha
  · rw [Function.iterate_succ_apply, hd, Function.iterate_fixed D.zero, map_zero]

theorem first_nonzero {a : A} (ha : a ∉ D.flat ε) :
    ∃ n : ℕ, ε (D^[n] a) ≠ 0 ∧ ∀ k < n, ε (D^[k] a) = 0 := by
  classical
  have he : ∃ n : ℕ, ε (D^[n] a) ≠ 0 := not_forall.mp (mt (D.mem_flat ε).mpr ha)
  exact ⟨Nat.find he, Nat.find_spec he, fun _ hk => not_not.mp (Nat.find_min he hk)⟩

variable [IsDomain K] [CharZero K]

/-- The order of the first nonzero derivative of a product is the sum
of the orders. In particular the product of nonflat elements is nonflat. -/
theorem prime : (D.flat ε).IsPrime where
  ne_top' := by
    intro he
    have hu : (1 : A) ∈ D.flat ε := he.symm ▸ (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A))
    exact one_ne_zero ((map_one ε).symm.trans (D.eval_eq_zero ε hu))
  mem_or_mem' := by
    intro a b hab
    by_contra! h
    obtain ⟨m, hm, hm'⟩ := D.first_nonzero ε h.1
    obtain ⟨n, hn, hn'⟩ := D.first_nonzero ε h.2
    have hzero := (D.mem_flat ε).mp hab (m+n)
    rw [D.iterate_mul, map_sum, Finset.sum_eq_single_of_mem (m,n)
      (Finset.mem_antidiagonal.mpr rfl)] at hzero
    · rw [map_nsmul, map_mul, nsmul_eq_mul] at hzero
      have hc : ((m+n).choose m : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      exact (mul_ne_zero hc (mul_ne_zero hm hn)) hzero
    · rintro ⟨i,j⟩ hij hne
      have he : i+j=m+n := Finset.mem_antidiagonal.mp hij
      have hlt : i < m ∨ j < n := by
        by_contra! hh
        exact hne (Prod.ext (by change i = m; omega) (by change j = n; omega))
      rw [map_nsmul, map_mul]
      rcases hlt with hi | hj
      · simp [hm' i hi]
      · simp [hn' j hj]

/-- Finite intersection property used for simultaneous evaluation. -/
theorem exists_nonvanishing {ι X : Type*} (S : Finset ι) (f : ι → A)
    (test : X → A →+* K) (hvan : ∀ a, (∀ x, test x a = 0) → a ∈ D.flat ε)
    (hf : ∀ i ∈ S, f i ∉ D.flat ε) :
    ∃ x, ∀ i ∈ S, test x (f i) ≠ 0 := by
  classical
  have hprod : ∏ i ∈ S, f i ∉ D.flat ε := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact (D.prime ε).one_notMem
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi]
      exact (D.prime ε).mul_notMem (hf i (Finset.mem_insert_self _ _))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  by_contra! h
  apply hprod
  apply hvan
  intro x
  obtain ⟨i,hi,he⟩ := h x
  rw [map_prod]
  exact Finset.prod_eq_zero hi he

end Differential
end RieszBases.Relations
