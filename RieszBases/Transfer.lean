module

public import RieszBases.RieszFamily

@[expose] public section

/-!
# Invariance properties of "admits a Riesz basis of exponentials"

* (i) `admits_congr_ae`: if `K =ᵐ K'`, then `K` admits a Riesz basis of exponentials iff `K'`
  does (the measures `volume.restrict K` and `volume.restrict K'` coincide).
* (ii) invariance under invertible affine maps `T x = A x + b` of `ℝ^d`:
  `isRieszBasisOfExponentials_preimage_affine` (if `{e_ξ}_{ξ ∈ Λ}` is a Riesz basis for `L²(K)`,
  then `{e_η}_{η ∈ Aᵀ Λ}` is a Riesz basis for `L²(T⁻¹ K)`), `admits_preimage_affine`,
  `admits_image_affine` and `admits_image_affine_iff`.

The proof of (ii) uses `e_η (A x + b) = e_η(b) e_{Aᵀ η}(x)`, the formula
`T_* volume = |det A|⁻¹ • volume`, and the transfer lemmas for `IsRieszFamily`.
-/

open MeasureTheory Set Submodule Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace RieszBases

variable {d : ℕ}

local notation "E^" d => EuclideanSpace ℝ (Fin d)

/-! ### (i) Sets that agree up to a null set -/

theorem isRieszBasisOfExponentials_congr_ae {K K' : Set (E^d)} (h : K =ᵐ[volume] K')
    (Λ : Set (E^d)) :
    IsRieszBasisOfExponentials K Λ ↔ IsRieszBasisOfExponentials K' Λ := by
  simp_rw [isRieszBasisOfExponentials_iff, Measure.restrict_congr_set h]

/-- (i) If `K` and `K'` agree up to a null set, then `K` admits a Riesz basis of exponentials iff
`K'` does. -/
theorem admits_congr_ae {K K' : Set (E^d)} (h : K =ᵐ[volume] K') :
    AdmitsRieszBasisOfExponentials K ↔ AdmitsRieszBasisOfExponentials K' := by
  unfold AdmitsRieszBasisOfExponentials
  simp_rw [isRieszBasisOfExponentials_congr_ae h]

/-! ### (ii) Invertible affine maps -/

/-- The affine map `x ↦ A x + b` as a measurable equivalence. -/
noncomputable def affineMeasurableEquiv (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d) : (E^d) ≃ᵐ (E^d) :=
  (A.toHomeomorph.trans (Homeomorph.addRight b)).toMeasurableEquiv

@[simp]
theorem coe_affineMeasurableEquiv (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d) :
    ⇑(affineMeasurableEquiv A b) = fun x => A x + b :=
  rfl

/-- The Jacobian factor of an invertible affine map. -/
theorem map_affine_volume (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d) :
    Measure.map (fun x => A x + b) (volume : Measure (E^d)) =
      ENNReal.ofReal |(LinearMap.det (A.toLinearEquiv : (E^d) →ₗ[ℝ] (E^d)))⁻¹| • volume := by
  have hdet : LinearMap.det (A.toLinearEquiv : (E^d) →ₗ[ℝ] (E^d)) ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hA := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (E^d)) hdet
  have : (fun x => A x + b) = (fun x => x + b) ∘ (A.toLinearEquiv : (E^d) →ₗ[ℝ] (E^d)) := rfl
  rw [this, ← Measure.map_map (measurable_add_const b)
    (f := ⇑(A.toLinearEquiv : (E^d) →ₗ[ℝ] (E^d))) A.continuous.measurable, hA,
    Measure.map_smul _ (measurable_add_const b).aemeasurable, map_add_right_eq_self]

theorem e_affine (A : (E^d) ≃L[ℝ] (E^d)) (b ξ x : E^d) :
    e ξ (A x + b) = e ξ b * e (ContinuousLinearMap.adjoint (A : (E^d) →L[ℝ] (E^d)) ξ) x := by
  rw [e_add_right, mul_comm]
  congr 1
  simp only [e, ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem adjoint_injective (A : (E^d) ≃L[ℝ] (E^d)) :
    Function.Injective (ContinuousLinearMap.adjoint (A : (E^d) →L[ℝ] (E^d))) := by
  intro η η' hηη'
  have hzero : ∀ x, ⟪η - η', (A : (E^d) →L[ℝ] (E^d)) x⟫_ℝ = 0 := fun x => by
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, hηη', sub_self, inner_zero_left]
  have h2 := hzero (A.symm (η - η'))
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    inner_self_eq_zero] at h2
  exact sub_eq_zero.1 h2

/-- (ii) If `{e_ξ}_{ξ ∈ Λ}` is a Riesz basis of exponentials for `L²(K)` and `T x = A x + b` is an
invertible affine map, then `{e_η}_{η ∈ Aᵀ Λ}` is a Riesz basis of exponentials for
`L²(T⁻¹ K)`. -/
theorem isRieszBasisOfExponentials_preimage_affine (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d)
    {K Λ : Set (E^d)} (h : IsRieszBasisOfExponentials K Λ) :
    IsRieszBasisOfExponentials ((fun x => A x + b) ⁻¹' K)
      (ContinuousLinearMap.adjoint (A : (E^d) →L[ℝ] (E^d)) '' Λ) := by
  rw [isRieszBasisOfExponentials_iff] at h ⊢
  set T := affineMeasurableEquiv A b with hT
  set B := ContinuousLinearMap.adjoint (A : (E^d) →L[ℝ] (E^d)) with hB_def
  set c := ENNReal.ofReal |(LinearMap.det (A.toLinearEquiv : (E^d) →ₗ[ℝ] (E^d)))⁻¹| with hc_def
  have hdet : LinearMap.det (A.toLinearEquiv : (E^d) →ₗ[ℝ] (E^d)) ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hc0 : c ≠ 0 := by
    rw [hc_def, Ne, ENNReal.ofReal_eq_zero, not_le, abs_pos]
    exact inv_ne_zero hdet
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hB : Function.Injective B := adjoint_injective A
  have h1 := (isRieszFamily_smul_measure_iff hc0 hc _).2 h
  have hmeas : c • volume.restrict K = Measure.map T (volume.restrict (T ⁻¹' K)) := by
    rw [← Measure.restrict_smul, ← MeasurableEquiv.restrict_map, coe_affineMeasurableEquiv,
      map_affine_volume]
  rw [hmeas, isRieszFamily_map_iff T.measurableEmbedding] at h1
  have h2 : (fun (ξ : Λ) => e (ξ : E^d) ∘ T) = fun (ξ : Λ) x => e (ξ : E^d) b * e (B ξ) x := by
    funext ξ x
    simp only [Function.comp_apply, coe_affineMeasurableEquiv, hT, hB_def]
    exact e_affine A b ξ x
  rw [h2, isRieszFamily_mul_unimodular_iff _ (fun ξ => norm_e _ _)] at h1
  have h3 := h1.comp_equiv (Equiv.Set.image B Λ hB).symm
  refine h3.congr ?_
  funext η
  congr 1
  exact congrArg Subtype.val ((Equiv.Set.image B Λ hB).apply_symm_apply η)

/-- (ii) Admitting a Riesz basis of exponentials is preserved by preimages under invertible affine
maps. -/
theorem admits_preimage_affine (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d) {K : Set (E^d)}
    (h : AdmitsRieszBasisOfExponentials K) :
    AdmitsRieszBasisOfExponentials ((fun x => A x + b) ⁻¹' K) := by
  obtain ⟨Λ, hΛ⟩ := h
  exact ⟨_, isRieszBasisOfExponentials_preimage_affine A b hΛ⟩

theorem image_affine_eq_preimage (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d) (K : Set (E^d)) :
    (fun x => A x + b) '' K = (fun y => A.symm y + -(A.symm b)) ⁻¹' K := by
  ext y
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [map_add] using hx
  · intro hy
    refine ⟨_, hy, ?_⟩
    simp [map_add, map_neg]

/-- (ii) Admitting a Riesz basis of exponentials is preserved by images under invertible affine
maps. -/
theorem admits_image_affine (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d) {K : Set (E^d)}
    (h : AdmitsRieszBasisOfExponentials K) :
    AdmitsRieszBasisOfExponentials ((fun x => A x + b) '' K) := by
  rw [image_affine_eq_preimage]
  exact admits_preimage_affine _ _ h

theorem admits_image_affine_iff (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d) (K : Set (E^d)) :
    AdmitsRieszBasisOfExponentials ((fun x => A x + b) '' K) ↔
      AdmitsRieszBasisOfExponentials K := by
  refine ⟨fun h => ?_, admits_image_affine A b⟩
  have hinj : Function.Injective (fun x => A x + b) := fun x y hxy =>
    A.injective (add_right_cancel hxy)
  have := admits_preimage_affine A b h
  rwa [Set.preimage_image_eq _ hinj] at this

theorem admits_preimage_affine_iff (A : (E^d) ≃L[ℝ] (E^d)) (b : E^d) (K : Set (E^d)) :
    AdmitsRieszBasisOfExponentials ((fun x => A x + b) ⁻¹' K) ↔
      AdmitsRieszBasisOfExponentials K := by
  refine ⟨fun h => ?_, admits_preimage_affine A b⟩
  have hsurj : Function.Surjective (fun x => A x + b) := fun y =>
    ⟨A.symm (y - b), by simp⟩
  have := admits_image_affine A b h
  rwa [Set.image_preimage_eq _ hsurj] at this

end RieszBases
