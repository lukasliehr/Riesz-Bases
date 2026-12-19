module

public import RieszBases.Sufficiency.Relations.Monomials

@[expose] public section

/-!
# Elimination of two coefficients in the Laurent ideal

Rather than constructing a localization isomorphism, keep track of the
identity after clearing a power of the chosen axis factor. The collection
of reducible elements is closed under addition and multiplication. The
identities supplied for the coefficient generators therefore suffice.
-/

open AddMonoidAlgebra

namespace RieszBases.Relations

variable {A : Type*} [CommRing A] {B : Subring A} {d p q f g : A}

def Reduces (B : Subring A) (d p q f : A) : Prop :=
  ∃ (n : ℕ) (u v r : A), r ∈ B ∧ d^n * f = p*u + q*v + r

theorem reduces_of_mem (d p q : A) (hf : f ∈ B) : Reduces B d p q f :=
  ⟨0,0,0,f,hf,by ring⟩

theorem Reduces.add (hf : Reduces B d p q f) (hg : Reduces B d p q g) (hd : d ∈ B) :
    Reduces B d p q (f+g) := by
  obtain ⟨n,u,v,r,hr,he⟩ := hf
  obtain ⟨m,s,t,w,hw,hg⟩ := hg
  refine ⟨n+m,d^m*u+d^n*s,d^m*v+d^n*t,d^m*r+d^n*w,
    add_mem (mul_mem (pow_mem hd _) hr) (mul_mem (pow_mem hd _) hw),?_⟩
  calc
    _ = d^m*(d^n*f) + d^n*(d^m*g) := by rw [pow_add]; ring
    _ = _ := by rw [he,hg]; ring

theorem Reduces.mul (hf : Reduces B d p q f) (hg : Reduces B d p q g) :
    Reduces B d p q (f*g) := by
  obtain ⟨n,u,v,r,hr,he⟩ := hf
  obtain ⟨m,s,t,w,hw,hg⟩ := hg
  refine ⟨n+m,u*(d^m*g)+r*s,v*(d^m*g)+r*t,r*w,mul_mem hr hw,?_⟩
  calc
    _ = (d^n*f)*(d^m*g) := by rw [pow_add]; ring
    _ = _ := by rw [he,hg]; ring

theorem Reduces.clear {T : Type*} [CommRing T] (hf : Reduces B d p q f)
    (φ : A →+* T) (hp : φ p = 0) (hq : φ q = 0) (h0 : φ f = 0)
    (hinj : ∀ r ∈ B, φ r = 0 → r = 0) :
    ∃ (k : ℕ) (U V : A), d^k * f = p*U + q*V := by
  obtain ⟨k,U,V,r,hr,he⟩ := hf
  have hh := congrArg φ he
  simp only [map_mul,map_add,hp,hq,h0,mul_zero,zero_mul,zero_add] at hh
  refine ⟨k,U,V,?_⟩
  rwa [hinj r hr hh.symm, add_zero] at he

variable {F K M : Type*} [Field F] [CharZero F] [Field K] [CharZero K]
  [AddCommGroup M] [Algebra F K]

/-- The subring with coefficients landing in B. -/
noncomputable def overRing (M : Type*) [AddCommGroup M] (φ : F →+* K)
    (B : Subalgebra ℚ K) : Subring (AddMonoidAlgebra F M) where
  carrier := {P | ∀ m, φ (P.coeff m) ∈ B}
  zero_mem' := by intro m; simp
  one_mem' := by
    classical
    intro m
    rw [one_def,coeff_single,Finsupp.single_apply]
    split <;> simp
  add_mem' := by
    intro a b ha hb m
    rw [coeff_add,Finsupp.add_apply,map_add]
    exact add_mem (ha _) (hb _)
  neg_mem' := by
    intro a ha m
    rw [coeff_neg,Finsupp.neg_apply,map_neg]
    exact neg_mem (ha _)
  mul_mem' := by
    intro a b ha hb m
    rw [coeff_mul_apply_left,Finsupp.sum,map_sum]
    exact B.sum_mem fun i _ => by rw [map_mul]; exact mul_mem (ha _) (hb _)

omit [Algebra F K] in
theorem single_over {φ : F →+* K} {B : Subalgebra ℚ K} {c : F}
    (hc : φ c ∈ B) (i : M) : single i c ∈ overRing M φ B := by
  classical
  intro m
  rw [coeff_single,Finsupp.single_apply]
  split
  · exact hc
  · simp

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem eliminate_coefficients {s : Set F} (hgen : IntermediateField.adjoin ℚ s = ⊤)
    (φ : Laurent F ι →ₐ[F] K) (B : Subalgebra ℚ K)
    (hinj : AlgebraicIndependent B (coords φ))
    (p q : Laurent F ι) (hp : φ p = 0) (hq : φ q = 0) (i : ι)
    (hr : RegularPair (restrictAxis F i p) (restrictAxis F i q))
    (hg : ∀ c ∈ s, Reduces (overRing (Lattice ι) (algebraMap F K) B)
      (axisFactor F i) p q (single 0 c))
    (f : Laurent F ι) (hf : φ f = 0) : ∃ U V, f = p * U + q * V := by
  let R := overRing (Lattice ι) (algebraMap F K) B
  let d := axisFactor F i
  have hm (m : Lattice ι) : single m (1 : F) ∈ R := single_over (by simp) m
  have hd : d ∈ R := sub_mem (hm _) (one_mem _)
  have hc : ∀ c ∈ Algebra.adjoin ℚ s, Reduces R d p q (single 0 c) := by
    intro c h
    induction h using Algebra.adjoin_induction with
    | mem c h => exact hg c h
    | algebraMap c =>
      apply reduces_of_mem
      apply single_over
      rw [← IsScalarTower.algebraMap_apply]
      exact B.algebraMap_mem _
    | add x y _ _ hx hy =>
      rw [single_add]
      exact hx.add hy hd
    | mul x y _ _ hx hy =>
      simpa only [single_mul_single,zero_add] using hx.mul hy
  obtain ⟨c,_,hc0,hcoef⟩ := clear_denominators hgen f
  let g := single 0 c * f
  have hgred : Reduces R d p q g := by
    have hh : ∀ T : Finset (Lattice ι), Reduces R d p q (∑ m ∈ T, single m (c * f.coeff m)) := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact reduces_of_mem _ _ _ (zero_mem R)
      | @insert m T h ih =>
        rw [Finset.sum_insert h]
        have h1 := (hc _ (hcoef m)).mul (reduces_of_mem d p q (hm m))
        rw [single_mul_single,zero_add,mul_one] at h1
        exact h1.add ih hd
    have he : g = ∑ m ∈ f.coeff.support, single m (c * f.coeff m) := by
      have hh := congrArg (fun x : Laurent F ι => single 0 c * x) (sum_coeff_single f)
      simpa only [Finsupp.sum, Finset.mul_sum,single_mul_single,zero_add] using hh.symm
    rw [he]
    exact hh _
  have hg0 : φ g = 0 := by rw [show g = single 0 c * f from rfl, map_mul, hf, mul_zero]
  obtain ⟨n,hs⟩ := hgred.clear φ.toRingHom hp hq hg0
    (fun r hr he => injective_over φ hinj r hr he)
  obtain ⟨U,V,hUV⟩ := cancel_axis_pow i hr n hs
  refine ⟨single 0 c⁻¹ * U,single 0 c⁻¹ * V,?_⟩
  calc
    f = single 0 c⁻¹ * g := by
      unfold g
      rw [← mul_assoc, single_mul_single,zero_add,inv_mul_cancel₀ hc0,← one_def,one_mul]
    _ = _ := by rw [hUV]; ring

end RieszBases.Relations
