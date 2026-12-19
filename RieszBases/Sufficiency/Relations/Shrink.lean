module

public import RieszBases.Sufficiency.Relations.Division

@[expose] public section

/-!
# Shrinking the two multiplier supports (Proposition 3.1, Step 5)

For each signed coordinate the top layers of p and q have just two
designated sites. Their translates by the allowed multiplier exponents
are disjoint. At a putative extreme exponent outside the cube the two
translated coefficients therefore give an invertible linear system.
-/

open Module AddMonoidAlgebra
open scoped Pointwise

namespace RieszBases.Relations

variable {F M : Type*} [CommRing F] [AddCommGroup M]
  {p q U V f : AddMonoidAlgebra F M} {w : M →+ ℝ}
  {D A Z : Set M} {a b k : ℝ}

/-- The support lies in a prescribed set of lattice exponents. -/
def Supported (D : Set M) (p : AddMonoidAlgebra F M) : Prop :=
  ∀ i ∈ p.coeff.support, i ∈ D

omit [AddCommGroup M] in
theorem Supported.mono (hp : Supported D p) (h : D ⊆ Z) : Supported Z p :=
  fun i hi => h (hp i hi)

theorem Supported.add (hp : Supported D p) (hq : Supported D q) : Supported D (p+q) := by
  classical
  intro i hi
  rw [coeff_add] at hi
  exact (Finset.mem_union.mp (Finsupp.support_add hi)).elim (hp i) (hq i)

theorem Supported.mul (hp : Supported A p) (hq : Supported D q) :
    Supported (A + D) (p*q) := by
  classical
  intro i hi
  obtain ⟨j,hj,l,hl,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset p q hi)
  exact Set.add_mem_add (hp _ hj) (hq _ hl)

omit [AddCommGroup M] in
theorem Supported.outside (hp : Supported D p) {i : M} (h : i ∉ D) : p.coeff i = 0 := by
  by_contra hn
  exact h (hp _ (Finsupp.mem_support_iff.mpr hn))

/-- The slice at height a is concentrated on at most the two indicated sites. -/
def TwoSites (w : M →+ ℝ) (a : ℝ) (i j : M) (p : AddMonoidAlgebra F M) : Prop :=
  Below w a p ∧ ∀ l ∈ p.coeff.support, w l = a → l = i ∨ l = j

theorem TwoSites.swap {i j : M} (h : TwoSites w a i j p) : TwoSites w a j i p :=
  ⟨h.1, fun l hl hle => (h.2 l hl hle).symm⟩

/-- At the site i + m the second site j cannot contribute. -/
theorem TwoSites.coeff_mul_extreme {i j m : M} (ht : TwoSites w a i j p)
    (hi : w i = a) (hm : m ∈ D)
    (hsep : ∀ r ∈ D, ∀ s ∈ D, i + r ≠ j + s)
    (hu : Below w (w m) U) (hD : Supported D U) :
    (p*U).coeff (i+m) = p.coeff i * U.coeff m := by
  classical
  rw [coeff_mul_apply_left, Finsupp.sum, Finset.sum_eq_single i]
  · rw [neg_add_cancel_left]
  · intro l hl hli
    suffices he : U.coeff (-l + (i+m)) = 0 by rw [he, mul_zero]
    by_contra hn
    have hu' := Finsupp.mem_support_iff.mpr hn
    have hbound := hu _ hu'
    rw [map_add, map_neg, map_add, hi] at hbound
    have he : w l = a := le_antisymm (ht.1 l hl) (by linarith)
    obtain rfl := (ht.2 l hl he).resolve_left hli
    exact hsep m hm _ (hD _ hu') (by rw [add_neg_cancel_left])
  · intro hn
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

/-- The determinant and geometric conditions used for one coordinate. -/
structure CapPair (w : M →+ ℝ) (b : ℝ) (D Z : Set M) (p q : AddMonoidAlgebra F M) where
  a : ℝ
  i : M
  j : M
  top₁ : w i = a
  top₂ : w j = a
  first : TwoSites w a i j p
  second : TwoSites w a i j q
  det : p.coeff i * q.coeff j - p.coeff j * q.coeff i ≠ 0
  sep : ∀ r ∈ D, ∀ s ∈ D, i + r ≠ j + s
  out₁ : ∀ m ∈ D, b < w m → i + m ∉ Z
  out₂ : ∀ m ∈ D, b < w m → j + m ∉ Z

variable [NoZeroDivisors F]

private theorem two_by_two {a b c d x y : F} (h : a*d - c*b ≠ 0)
    (h₁ : a*x + b*y = 0) (h₂ : c*x + d*y = 0) : x = 0 ∧ y = 0 := by
  have hx : (a*d - c*b)*x = 0 := by
    calc
      _ = d*(a*x + b*y) - b*(c*x + d*y) := by ring
      _ = 0 := by rw [h₁, h₂]; simp
  have hy : (a*d - c*b)*y = 0 := by
    calc
      _ = a*(c*x + d*y) - c*(a*x + b*y) := by ring
      _ = 0 := by rw [h₁, h₂]; simp
  exact ⟨(mul_eq_zero.mp hx).resolve_left h, (mul_eq_zero.mp hy).resolve_left h⟩

theorem CapPair.shrink (H : CapPair w b D Z p q)
    (hf : Supported Z (p * U + q * V)) (hu : Supported D U) (hv : Supported D V) :
    Below w b U ∧ Below w b V := by
  classical
  suffices hh : ∀ l ∈ U.coeff.support ∪ V.coeff.support, w l ≤ b from
    ⟨fun l hl => hh l (Finset.mem_union_left _ hl),
     fun l hl => hh l (Finset.mem_union_right _ hl)⟩
  intro l hl
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (U.coeff.support ∪ V.coeff.support) w ⟨l,hl⟩
  refine (hmax _ hl).trans ?_
  by_contra! hmb
  have hD := (Finset.mem_union.mp hm).elim (hu _) (hv _)
  have hU : Below w (w m) U := fun _ h => hmax _ (Finset.mem_union_left _ h)
  have hV : Below w (w m) V := fun _ h => hmax _ (Finset.mem_union_right _ h)
  have hh₁ := hf.outside (H.out₁ m hD hmb)
  have hh₂ := hf.outside (H.out₂ m hD hmb)
  have hs : ∀ r ∈ D, ∀ s ∈ D, H.j + r ≠ H.i + s :=
    fun r hr s hs => (H.sep s hs r hr).symm
  rw [coeff_add, Finsupp.add_apply, H.first.coeff_mul_extreme H.top₁ hD H.sep hU hu,
    H.second.coeff_mul_extreme H.top₁ hD H.sep hV hv] at hh₁
  rw [coeff_add, Finsupp.add_apply, H.first.swap.coeff_mul_extreme H.top₂ hD hs hU hu,
    H.second.swap.coeff_mul_extreme H.top₂ hD hs hV hv] at hh₂
  obtain ⟨h₁,h₂⟩ := two_by_two H.det hh₁ hh₂
  exact (Finset.mem_union.mp hm).elim (fun h => Finsupp.mem_support_iff.mp h h₁)
    (fun h => Finsupp.mem_support_iff.mp h h₂)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [UniqueSums M]
  {L : M →+ (E →ₗ[ℝ] ℝ)} {h : E → ℝ} {η : ℝ} {y : E →ₗ[ℝ] ℝ}

/-- Step 5 in a form independent of the choices of signed coordinates.
The small set A is the intersection of their half-spaces. -/
theorem NewtonPair.divide_shrink {ι : Type*} (H : NewtonPair L h p q)
    (hd : 3 ≤ finrank ℝ E) (hη : η < 1)
    (w : ι → M →+ ℝ) (b : ι → ℝ)
    (hA : ∀ m, m ∈ A ↔ ∀ i, w i m ≤ b i)
    (hD : ∀ X, InBody L h η y X → Supported D (F := F) X)
    (hsmall : ∀ X, Supported A (F := F) X → InBody L h η y X)
    (hcap : ∀ i, Nonempty (CapPair (w i) (b i) D Z p q))
    (hf : InBody L h (1+η) y f) (hZ : Supported Z f) (hi : ∃ U V, f = p * U + q * V) :
    ∃! UV : AddMonoidAlgebra F M × AddMonoidAlgebra F M,
      Supported A UV.1 ∧ Supported A UV.2 ∧ f = p * UV.1 + q * UV.2 := by
  obtain ⟨⟨U,V⟩, ⟨hu,hv,he⟩, huniq⟩ := H.division hd hη hf hi
  change f = p * U + q * V at he
  rw [he] at hZ
  have hh (i : ι) : Below (w i) (b i) U ∧ Below (w i) (b i) V := by
    obtain ⟨C⟩ := hcap i
    exact C.shrink hZ (hD _ hu) (hD _ hv)
  refine ⟨(U,V), ⟨?_,?_,he⟩, ?_⟩
  · exact fun m hm => (hA m).mpr fun i => (hh i).1 m hm
  · exact fun m hm => (hA m).mpr fun i => (hh i).2 m hm
  · rintro ⟨S,T⟩ ⟨hs,ht,hst⟩
    exact huniq _ ⟨hsmall _ hs, hsmall _ ht, hst⟩

end RieszBases.Relations
