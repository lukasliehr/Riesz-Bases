module

public import RieszBases.Sufficiency.Relations.Jets
public import RieszBases.Sufficiency.Relations.Shrink
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section

/-!
# The Laurent tangent derivation

For additive weights a,b,w on the exponent lattice, each Euler derivation
acts diagonally on monomials. The determinant of the Jacobian of p,q,f
for these three derivations defines a differential operator D on f. It
kills p,q, and on exponents annihilated by a,b reduces to the w-derivation
times the leading 2-by-2 minor. At a nonsingular point any polynomial of
this last kind flat for D must be zero if w separates those exponents.
-/

open AddMonoidAlgebra

namespace RieszBases.Relations

variable {F M : Type*} [CommRing F] [AddCommGroup M]
local notation "Poly" => AddMonoidAlgebra F M

/-- Evaluation with every monomial equal to one. -/
noncomputable def aug : Poly →+* F := (AddMonoidAlgebra.lift F F M 1).toRingHom

@[simp] theorem aug_single (i : M) (c : F) : aug (single i c) = c := by
  simp [aug]

noncomputable def scaleCoeffs (w : M →+ F) (p : Poly) : Poly :=
  ⟨Finsupp.onFinset p.coeff.support (fun i => w i * p.coeff i) (fun _ hi =>
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi))⟩

@[simp] theorem scaleCoeffs_apply (w : M →+ F) (p : Poly) (i : M) :
    (scaleCoeffs w p).coeff i = w i * p.coeff i := rfl

theorem scaleCoeffs_add (w : M →+ F) (p q : Poly) :
    scaleCoeffs w (p+q) = scaleCoeffs w p + scaleCoeffs w q := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  simp [mul_add]

theorem scaleCoeffs_single (w : M →+ F) (m : M) (c : F) :
    scaleCoeffs w (single m c) = single m (w m * c) := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  simp only [scaleCoeffs_apply, coeff_single, Finsupp.single_apply]
  by_cases h : m = i <;> simp [h]

theorem scaleCoeffs_mul (w : M →+ F) (p q : Poly) :
    scaleCoeffs w (p*q) = p * scaleCoeffs w q + scaleCoeffs w p * q := by
  have hz : scaleCoeffs w 0 = 0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    simp
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [hz]
  | add x y hx hy =>
    rw [add_mul, scaleCoeffs_add, hx, hy, scaleCoeffs_add]
    ring
  | single i c =>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp [hz]
    | add x y hx hy =>
      rw [mul_add, scaleCoeffs_add, hx, hy, scaleCoeffs_add]
      ring
    | single j d =>
      rw [single_mul_single, scaleCoeffs_single, scaleCoeffs_single, scaleCoeffs_single,
        single_mul_single, single_mul_single, ← single_add, map_add]
      congr 1
      ring

noncomputable def euler (w : M →+ F) : Differential (Poly) where
  toFun := scaleCoeffs w
  map_zero' := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    simp
  map_add' := scaleCoeffs_add w
  product := scaleCoeffs_mul w

theorem euler_apply (w : M →+ F) (p : Poly) (i : M) :
    (euler w p).coeff i = w i * p.coeff i := scaleCoeffs_apply _ _ _

theorem euler_single (w : M →+ F) (i : M) (c : F) :
    euler w (single i c) = single i (w i * c) := scaleCoeffs_single _ _ _

variable (a b w : M →+ F) (p q : AddMonoidAlgebra F M)

/-- A signed minor of the Laurent Jacobian. -/
noncomputable def minor (a b : M →+ F) (p q : Poly) : Poly :=
  euler a p * euler b q - euler b p * euler a q

/-- The determinant differential, leaving the last row variable. -/
noncomputable def tangent : Differential (Poly) where
  toFun x := minor a b p q * euler w x + minor b w p q * euler a x + minor w a p q * euler b x
  map_zero' := by simp
  map_add' x y := by simp only [Differential.add]; ring
  product x y := by
    dsimp
    simp only [Differential.mul]
    ring

theorem tangent_apply (x : Poly) : tangent a b w p q x =
    minor a b p q * euler w x + minor b w p q * euler a x + minor w a p q * euler b x := rfl

theorem tangent_left : tangent a b w p q p = 0 := by
  rw [tangent_apply]
  unfold minor
  ring

theorem tangent_right : tangent a b w p q q = 0 := by
  rw [tangent_apply]
  unfold minor
  ring

noncomputable def flatIdeal : Ideal (Poly) := (tangent a b w p q).flat aug

theorem left_flat (hp : aug p = 0) : p ∈ flatIdeal a b w p q :=
  Differential.mem_of_zero _ _ hp (tangent_left a b w p q)

theorem right_flat (hq : aug q = 0) : q ∈ flatIdeal a b w p q :=
  Differential.mem_of_zero _ _ hq (tangent_right a b w p q)

variable [IsDomain F] [CharZero F]

instance flatIdeal_prime : (flatIdeal a b w p q).IsPrime := Differential.prime _ _

theorem euler_stable (hd : aug (minor a b p q) ≠ 0) {x : Poly}
    (hx : x ∈ flatIdeal a b w p q) (ha : euler a x = 0) (hb : euler b x = 0) :
    euler w x ∈ flatIdeal a b w p q := by
  have ht := (tangent a b w p q).stable aug hx
  rw [tangent_apply, ha, hb, mul_zero, mul_zero, add_zero, add_zero] at ht
  exact ((Differential.prime _ _).mem_or_mem ht).resolve_left
    (fun h => hd (Differential.eval_eq_zero _ _ h))

omit [IsDomain F] [CharZero F] in
theorem euler_eq_zero_of_supported {S : Set M} {x : Poly}
    (ha : ∀ i ∈ S, a i = 0) (hx : Supported S x) : euler a x = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [euler_apply, coeff_zero, Finsupp.zero_apply]
  by_cases hi : i ∈ S
  · rw [ha i hi, zero_mul]
  · rw [hx.outside hi, mul_zero]

omit [IsDomain F] [CharZero F] in
/-- Twisted Euler differentiation removes one chosen weight. -/
theorem diff_coeff (x : Poly) (i j : M) :
    (euler w x - single 0 (w i) * x).coeff j = (w j - w i) * x.coeff j := by
  rw [coeff_sub, Finsupp.sub_apply, euler_apply, coeff_single_mul_apply, neg_zero,
    zero_add, sub_mul]

/-- Free monomials remain independent in the quotient by the jet ideal. -/
theorem eq_zero_of_flat_supported (hd : aug (minor a b p q) ≠ 0)
    {S : Set M} (ha : ∀ i ∈ S, a i = 0) (hb : ∀ i ∈ S, b i = 0)
    (hw : Set.InjOn w S) {x : Poly} (hx : x ∈ flatIdeal a b w p q)
    (hs : Supported S x) : x = 0 := by
  classical
  suffices hh : ∀ T : Finset M, ∀ X : Poly, X.coeff.support ⊆ T →
      X ∈ flatIdeal a b w p q → Supported S X → X = 0 from
    hh _ x (Finset.Subset.refl _) hx hs
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro X ht _ _
    exact coeff_eq_zero.mp (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp ht))
  | @insert i T hi ih =>
    intro X ht hf hS
    by_cases hmem : i ∈ X.coeff.support
    · let Y := euler w X - single 0 (w i) * X
      have hy : Y ∈ flatIdeal a b w p q :=
        (flatIdeal a b w p q).sub_mem
          (euler_stable a b w p q hd hf (euler_eq_zero_of_supported _ ha hS)
            (euler_eq_zero_of_supported _ hb hS))
          (Ideal.mul_mem_left _ _ hf)
      have hsupp (j : M) (hj : j ∈ Y.coeff.support) : j ∈ X.coeff.support ∧ j ≠ i := by
        rw [Finsupp.mem_support_iff, show Y = _ from rfl, diff_coeff] at hj
        exact ⟨Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hj),
          fun he => hj (by rw [he, sub_self, zero_mul])⟩
      have hy0 : Y = 0 := ih Y (fun j hj => (Finset.mem_insert.mp (ht (hsupp j hj).1)).resolve_left
        (hsupp j hj).2) hy (fun j hj => hS _ (hsupp j hj).1)
      have hX : X = single i (X.coeff i) := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
        rw [coeff_single, Finsupp.single_apply]
        by_cases hij : i = j
        · simp [hij]
        rw [ite_eq_right hij]
        by_contra hn
        have hji := Finsupp.mem_support_iff.mpr hn
        have h1 : (w j - w i) * X.coeff j = 0 := by
          rw [← diff_coeff, show euler w X - _ = 0 from hy0, coeff_zero, Finsupp.zero_apply]
        exact hij (hw (hS i hmem) (hS j hji)
          (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hn)).symm)
      have h0 := (tangent a b w p q).eval_eq_zero aug hf
      rw [hX, aug_single] at h0
      rw [hX, h0, single_zero]
    · apply ih X _ hf hS
      intro j hj
      exact (Finset.mem_insert.mp (ht hj)).resolve_left (fun h => hmem (h ▸ hj))

end RieszBases.Relations
