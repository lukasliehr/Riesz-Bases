module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted layers in the Laurent polynomial ring

We use `AddMonoidAlgebra F M` with M the additive exponent lattice.
A degree bound is a predicate on the support. A top layer may consist of
several monomials, and a zero polynomial satisfies every degree bound.
-/

open AddMonoidAlgebra
open scoped Pointwise

namespace RieszBases.Relations

variable {F M : Type*} [CommRing F] [AddCommGroup M]
local notation "Poly" => AddMonoidAlgebra F M

/-- All the weights of the support are ≤ a. -/
def Below (w : M →+ ℝ) (a : ℝ) (p : Poly) : Prop :=
  ∀ m ∈ p.coeff.support, w m ≤ a

/-- Part of p of weight exactly a. -/
noncomputable def layer (w : M →+ ℝ) (a : ℝ) (p : Poly) : Poly :=
  ⟨p.coeff.filter (fun m => w m = a)⟩

theorem layer_apply (w : M →+ ℝ) (a : ℝ) (p : Poly) (m : M) :
    (layer w a p).coeff m = if w m = a then p.coeff m else 0 := rfl

theorem mem_layer {w : M →+ ℝ} {a : ℝ} {p : Poly} {m : M} :
    m ∈ (layer w a p).coeff.support ↔ m ∈ p.coeff.support ∧ w m = a := by
  simp only [layer, Finsupp.support_filter, Finset.mem_filter]

theorem layer_add (w : M →+ ℝ) (a : ℝ) (p q : Poly) :
    layer w a (p + q) = layer w a p + layer w a q := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  simp only [layer_apply, coeff_add, Finsupp.add_apply]
  split <;> simp

theorem layer_neg (w : M →+ ℝ) (a : ℝ) (p : Poly) :
    layer w a (-p) = -layer w a p := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  simp only [layer_apply, coeff_neg, Finsupp.neg_apply]
  split <;> simp

theorem layer_sub (w : M →+ ℝ) (a : ℝ) (p q : Poly) :
    layer w a (p - q) = layer w a p - layer w a q := by
  rw [sub_eq_add_neg, layer_add, layer_neg, sub_eq_add_neg]

theorem layer_layer (w : M →+ ℝ) (a : ℝ) (p : Poly) :
    layer w a (layer w a p) = layer w a p := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  simp only [layer_apply]
  split <;> rfl

variable {p q : AddMonoidAlgebra F M} {w : M →+ ℝ} {a b k : ℝ}

theorem Below.mono (hp : Below w a p) (h : a ≤ b) : Below w b p :=
  fun i hi => (hp i hi).trans h

theorem Below.add (hp : Below w a p) (hq : Below w a q) : Below w a (p + q) := by
  classical
  intro i hi
  rw [coeff_add] at hi
  exact (Finset.mem_union.mp (Finsupp.support_add hi)).elim (hp i) (hq i)

theorem Below.neg (hp : Below w a p) : Below w a (-p) := by
  intro i hi
  rw [coeff_neg, Finsupp.support_neg] at hi
  exact hp _ hi

theorem Below.sub (hp : Below w a p) (hq : Below w a q) : Below w a (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem Below.mul (hp : Below w a p) (hq : Below w b q) : Below w (a + b) (p * q) := by
  classical
  intro m hm
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset p q hm)
  rw [map_add]
  exact add_le_add (hp _ hi) (hq _ hj)

theorem below_layer (w : M →+ ℝ) (a : ℝ) (p : Poly) : Below w a (layer w a p) :=
  fun _ hi => (mem_layer.mp hi).2.le

theorem Below.layer_eq_zero (hp : Below w a p) (hk : a < k) : layer w k p = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  rw [layer_apply, coeff_zero, Finsupp.zero_apply]
  split
  next h =>
    by_contra ht
    exact hk.not_ge (h ▸ hp m (Finsupp.mem_support_iff.mpr ht))
  · rfl

theorem layer_ne_zero (hm : ∃ m ∈ p.coeff.support, w m = a) : layer w a p ≠ 0 := by
  obtain ⟨m, hm, he⟩ := hm
  have hn : m ∈ (layer w a p).coeff.support := mem_layer.mpr ⟨hm, he⟩
  intro hz
  simp [hz] at hn

theorem layer_zero_excludes (hz : layer w a p = 0) {m : M} (hm : m ∈ p.coeff.support) :
    w m ≠ a := fun h => layer_ne_zero ⟨m, hm, h⟩ hz

theorem exists_top (w : M →+ ℝ) (hp : p ≠ 0) :
    ∃ a : ℝ, Below w a p ∧ layer w a p ≠ 0 := by
  obtain ⟨m, hm, ht⟩ := Finset.exists_max_image p.coeff.support w
    (Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hp))
  exact ⟨w m, ht, layer_ne_zero ⟨m, hm, rfl⟩⟩

/-- Coefficient at m of a product with one pure layer. -/
theorem coeff_layer_mul (w : M →+ ℝ) (p q : Poly) (a : ℝ) (m : M) :
    (layer w a p * q).coeff m =
      ∑ i ∈ p.coeff.support, if w i = a then p.coeff i * q.coeff (-i + m) else 0 := by
  rw [coeff_mul_apply_left, Finsupp.sum, ← Finset.sum_filter]
  change ∑ i ∈ (p.coeff.filter (fun i => w i = a)).support, _ = _
  rw [Finsupp.support_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [layer_apply, ite_eq_left (Finset.mem_filter.mp hi).2]

theorem layer_mul_pure (w : M →+ ℝ) (p q : Poly) (a b : ℝ) :
    layer w (a+b) (layer w a p * q) = layer w a p * layer w b q := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  rw [layer_apply, coeff_layer_mul, coeff_layer_mul]
  by_cases hm : w m = a+b
  · rw [ite_eq_left hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = a
    · have h : w (-i + m) = b := by rw [map_add, map_neg, hi, hm]; ring
      rw [layer_apply, ite_eq_left h]
    · simp [hi]
  · rw [ite_eq_right hm, eq_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : w i = a
    · have h : w (-i + m) ≠ b := by rw [map_add, map_neg, hi]; intro he; exact hm (by linarith)
      rw [layer_apply, ite_eq_right h]
      simp
    · simp [hi]

/-- At the sum of two upper bounds only the two highest layers contribute. -/
theorem layer_mul (hp : Below w a p) (hq : Below w b q) :
    layer w (a+b) (p*q) = layer w a p * layer w b q := by
  rw [← layer_mul_pure]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  rw [layer_apply, layer_apply]
  split
  next hm =>
    rw [coeff_mul_apply_left, coeff_layer_mul, Finsupp.sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    split
    · rfl
    next h =>
      have hz : q.coeff (-i+m) = 0 := by
        by_contra hh
        have h1 := hq _ (Finsupp.mem_support_iff.mpr hh)
        rw [map_add, map_neg] at h1
        exact h (by linarith [hp _ hi])
      rw [hz, mul_zero]
  · rfl

/-- Taking a factor out of a weighted support bound. -/
theorem below_of_mul [NoZeroDivisors F] [UniqueSums M]
    (hp : Below w a p) (ht : layer w a p ≠ 0) (hm : Below w k (p * q)) :
    Below w (k - a) q := by
  by_cases hq : q = 0
  · intro i hi
    simp [hq] at hi
  obtain ⟨b, hb, hne⟩ := exists_top w hq
  have h : a+b ≤ k := by
    by_contra! h
    exact mul_ne_zero ht hne ((layer_mul hp hb).symm.trans (hm.layer_eq_zero h))
  exact hb.mono (by linarith)

end RieszBases.Relations
