module

public import RieszBases.Sufficiency.Relations.Axis
public import RieszBases.Sufficiency.Relations.Forms

@[expose] public section

/-!
# Generic initial forms for Proposition 3.1

The terms indexed by i have rational Laurent part X^(v i) - 1. In a
nonzero direction the top terms are pure monomials. In direction zero
we use two different coordinate monomials. They also work after setting
a third coordinate to one.
-/

open AddMonoidAlgebra IntermediateField

namespace RieszBases.Relations

variable {F I M ι E : Type*} [Field F] [CharZero F] [AddCommGroup M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two lists of coefficients which freely generate the coefficient field. -/
structure Parameters (α β : I → F) : Prop where
  independent : AlgebraicIndependent ℚ (Sum.elim α β)
  generates : adjoin ℚ (Set.range (Sum.elim α β)) = ⊤

variable {α β : I → F}

theorem Parameters.left (h : Parameters α β) : AlgebraicIndependent ℚ α :=
  h.independent.comp Sum.inl Sum.inl_injective

theorem Parameters.right (h : Parameters α β) : AlgebraicIndependent ℚ β :=
  h.independent.comp Sum.inr Sum.inr_injective

/-- Rational monomial and its difference from one. -/
noncomputable def mono (v : I → M) (i : I) : AddMonoidAlgebra ℚ M := single (v i) 1
noncomputable def diff (v : I → M) (i : I) : AddMonoidAlgebra ℚ M := mono v i - 1

@[simp] theorem extend_mono (F : Type*) [Field F] [CharZero F] (v : I → M) (i : I) :
    extendCoeffs F (mono v i) = single (v i) 1 := by
  rw [mono, extendCoeffs, mapRingHom_single, map_one]

@[simp] theorem extend_diff (F : Type*) [Field F] [CharZero F] (v : I → M) (i : I) :
    extendCoeffs F (diff v i) = single (v i) 1 - 1 := by
  rw [diff, map_sub, map_one, extend_mono]

theorem single_one_unit (F : Type*) [Field F] (m : M) :
    IsUnit (single m (1 : F)) := by
  refine ⟨⟨_,single (-m) 1,?_,?_⟩,rfl⟩ <;> simp [single_mul_single, one_def]

theorem Parameters.monomial_regular [UniqueSums M] (h : Parameters α β)
    {s : Finset I} (hs : s.Nonempty) (v : I → M) :
    RegularPair (form s α (mono v)) (form s β (mono v)) := by
  obtain ⟨j,hj⟩ := hs
  refine form_regular h.independent h.generates hj (single_ne_zero.mpr one_ne_zero) ?_
  intro B
  rw [extend_mono]
  exact (single_one_unit _ _).dvd_mul_left.mp

variable [Fintype I]

/-- The Laurent polynomial with prescribed zero at the identity. -/
noncomputable def poly (α : I → F) (v : I → M) : AddMonoidAlgebra F M :=
  form Finset.univ α (diff v)

theorem poly_eq (α : I → F) (v : I → M) :
    poly α v = ∑ i, (single (v i) (α i) - single 0 (α i)) := by
  simp [poly,form,mul_sub,single_mul_single]

theorem poly_aug (α : I → F) (v : I → M) : aug (poly α v) = 0 := by
  rw [poly_eq, map_sum]
  exact Finset.sum_eq_zero fun _ _ => by rw [map_sub,aug_single,aug_single,sub_self]

theorem poly_coeff {v : I → M} (hv : Function.Injective v) (i : I)
    (hi : v i ≠ 0) : (poly α v).coeff (v i) = α i := by
  classical
  rw [poly_eq, coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_apply, hi.symm,
    ite_false, sub_zero, hv.eq_iff]
  simp

theorem poly_support {v : I → M} {w : M →+ ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hv : ∀ i, w (v i) ≤ a) : Below w a (poly α v) := by
  classical
  intro m hm
  by_contra! h
  have hn : m ≠ 0 := fun he => by rw [he,map_zero] at h; exact ha.not_gt h
  apply Finsupp.mem_support_iff.mp hm
  rw [poly_eq, coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : v j ≠ m := fun e => h.not_ge (e ▸ hv j)
  simp [hne,hn.symm]

/-- Coefficientwise normalization of a nonzero exposed layer. -/
theorem poly_layer {w : M →+ ℝ} {a : ℝ} (ha : 0 < a) (α : I → F) (v : I → M) :
    layer w a (poly α v) = form (Finset.univ.filter fun i => w (v i) = a) α (mono v) := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  rw [layer_apply, poly_eq, coeff_sum, Finsupp.finsetSum_apply, form, coeff_sum,
    Finsupp.finsetSum_apply, Finset.sum_filter, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extend_mono, single_mul_single, zero_add, mul_one]
  by_cases hm : m = 0
  · subst m
    by_cases h : v i = 0
    · simp [h,ha.ne]
    · simp [h,ha.ne]
  · by_cases hi : v i = m
    · simp [hi,Ne.symm hm]
    · simp [hi,Ne.symm hm]

variable [DecidableEq ι]

theorem restrict_poly (i : ι) (α : I → F) (v : I → Lattice ι) :
    restrictAxis F i (poly α v) = poly α (dropCoord i ∘ v) := by
  simp [poly_eq]

theorem poly_ne_axis {v : I → Lattice ι} (hi : AlgebraicIndependent ℚ α)
    {j : I} {k : ι} (he : v j = axis k) : poly α v ≠ 0 := by
  refine form_ne hi (Finset.mem_univ j) ?_
  unfold diff mono
  rw [he]
  exact axisFactor_ne _

/-- Two signed-coordinate exponents suffice for regularity, with no
injectivity requirement on v after dropping another coordinate. -/
theorem Parameters.poly_regular (h : Parameters α β) {v : I → Lattice ι}
    {i j : I} {k l : ι} (hk : v i = axis k) (hl : v j = axis l) (hne : l ≠ k) :
    RegularPair (poly α v) (poly β v) := by
  refine form_regular h.independent h.generates (Finset.mem_univ i) ?_ ?_
  · unfold diff mono
    rw [hk]
    exact axisFactor_ne _
  · intro B
    rw [extend_diff, hk]
    refine cancel_axis_single k (q := poly β v) ?_ B
    rw [restrict_poly]
    exact poly_ne_axis h.right (j := j) (k := l) (by
      rw [Function.comp_apply, hl, dropCoord_axis_of_ne hne])

theorem Parameters.restrict_regular (h : Parameters α β) {v : I → Lattice ι}
    {i j : I} {k l r : ι} (hk : v i = axis k) (hl : v j = axis l)
    (hne : l ≠ k) (hkr : k ≠ r) (hlr : l ≠ r) :
    RegularPair (restrictAxis F r (poly α v)) (restrictAxis F r (poly β v)) := by
  rw [restrict_poly, restrict_poly]
  exact h.poly_regular (i := i) (j := j) (k := k) (l := l)
    (by rw [Function.comp_apply,hk,dropCoord_axis_of_ne hkr])
    (by rw [Function.comp_apply,hl,dropCoord_axis_of_ne hlr]) hne


/-- If the finite list has the stated supporting function, the two
polynomials on it satisfy every hypothesis of Laurent division. -/
theorem Parameters.newton (H : Parameters α β) {v : I → Lattice ι}
    {i j : I} {k l : ι} (hk : v i = axis k) (hl : v j = axis l) (hne : l ≠ k)
    {L : Lattice ι →+ (E →ₗ[ℝ] ℝ)} {h : E → ℝ}
    (hpos : ∀ u, u ≠ 0 → 0 < h u)
    (hub : ∀ u t, L (v t) u ≤ h u) (hmax : ∀ u, ∃ t, L (v t) u = h u) :
    NewtonPair L h (poly α v) (poly β v) := by
  have hzero : h 0 = 0 := by
    obtain ⟨t,ht⟩ := hmax 0
    rw [map_zero] at ht
    exact ht.symm
  have hnn : ∀ u, 0 ≤ h u := fun u => by
    by_cases hu : u = 0
    · simp [hu,hzero]
    exact (hpos u hu).le
  have hl0 (x : Laurent F ι) : layer (weightAt L 0) (h 0) x = x := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun t => ?_)
    rw [layer_apply,weightAt_apply,map_zero,hzero,ite_eq_left rfl]
  have hs (u : E) :
      (Finset.univ.filter fun t => weightAt L u (v t) = h u).Nonempty := by
    obtain ⟨t,ht⟩ := hmax u
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  have htop (γ : I → F) (hi : AlgebraicIndependent ℚ γ) (u : E) :
      layer (weightAt L u) (h u) (poly γ v) ≠ 0 := by
    by_cases hu : u = 0
    · rw [hu,hl0]
      exact poly_ne_axis hi hk
    rw [poly_layer (hpos u hu)]
    obtain ⟨t,ht⟩ := hs u
    exact form_ne hi ht (single_ne_zero.mpr one_ne_zero)
  refine ⟨hpos, fun u => poly_support (hnn u) (hub u),
    fun u => poly_support (hnn u) (hub u), htop α H.left, htop β H.right, ?_⟩
  intro u
  by_cases hu : u = 0
  · rw [hu,hl0,hl0]
    exact H.poly_regular hk hl hne
  rw [poly_layer (hpos u hu),poly_layer (hpos u hu)]
  exact H.monomial_regular (hs u) v

end RieszBases.Relations
