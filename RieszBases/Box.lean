module

public import RieszBases.Transfer

@[expose] public section

/-!
# Boxes admit (orthogonal) Riesz bases of exponentials

* `isRieszFamily_torus`: the monomials `mFourier n`, `n ∈ ℤ^d`, form an orthonormal basis of
  `L²` of the torus `(ℝ/ℤ)^d` (Mathlib: `UnitAddTorus.orthonormal_mFourier` and
  `UnitAddTorus.span_mFourierLp_closure_eq_top`).
* `measurePreserving_torusEmb`: the torus is identified, measure-preservingly, with the
  half-open cube `(0,1]^d ⊆ ℝ^d`, and `mFourier n` corresponds to `e_n`.
* `isRieszBasisOfExponentials_unitCube`: `{e_n}_{n ∈ ℤ^d}` is a Riesz basis (indeed an orthonormal
  basis) of `L²([0,1]^d)`; the half-open and the closed cube differ by a null set.
* `admits_box`: every box `{x | ∀ i, a i ≤ x i ≤ b i}` with `a i < b i` admits a Riesz basis of
  exponentials (it is the preimage of the unit cube under an invertible affine map).
-/

open MeasureTheory Set Submodule Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace RieszBases

/-- The normalised Haar measure on `ℝ/ℤ`, as in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`. -/
local instance instMeasureSpaceUnitAddCircleBox : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {d : ℕ}

local notation "E^" d => EuclideanSpace ℝ (Fin d)

/-! ### The torus -/

/-- The monomials on the torus `(ℝ/ℤ)^d` form a Riesz basis (in fact an orthonormal basis). -/
theorem isRieszFamily_torus :
    IsRieszFamily (volume : Measure (UnitAddTorus (Fin d)))
      (fun n : Fin d → ℤ => ⇑(UnitAddTorus.mFourier n)) := by
  rw [← isRieszBasisLp_iff_isRieszFamily]
  exact isRieszBasisLp_of_orthonormal UnitAddTorus.orthonormal_mFourier
    (UnitAddTorus.span_mFourierLp_closure_eq_top (by norm_num))
    (fun n => UnitAddTorus.coeFn_mFourierLp 2 n)

/-! ### From the torus to the unit cube -/

/-- The integer vector `n ∈ ℤ^d` as an element of `ℝ^d`. -/
def intVec (n : Fin d → ℤ) : E^d := WithLp.toLp 2 (fun i => (n i : ℝ))

theorem intVec_injective : Function.Injective (intVec (d := d)) := by
  intro n m h
  funext i
  have := congrArg (fun x : E^d => x i) h
  simpa [intVec] using this

/-- The half-open cube `(0,1]^d` in `Fin d → ℝ`, written as in `UnitAddTorus.measurableEquivPiIoc`. -/
def piIocCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)}

theorem measurableSet_piIocCube : MeasurableSet (piIocCube d) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

/-- The half-open unit cube `(0,1]^d` in `ℝ^d`. -/
def iocCube (d : ℕ) : Set (E^d) := {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}

theorem measurableSet_iocCube : MeasurableSet (iocCube d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi' (X := fun _ : Fin d => ℝ) fun _ => measurableSet_Ioc)

/-- The closed unit cube `[0,1]^d` in `ℝ^d`. -/
def unitCube (d : ℕ) : Set (E^d) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The embedding of the torus `(ℝ/ℤ)^d` onto the half-open cube `(0,1]^d ⊆ ℝ^d`. -/
def torusEmb (d : ℕ) : UnitAddTorus (Fin d) → E^d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ∘ Subtype.val ∘ (UnitAddTorus.measurableEquivPiIoc 0)

theorem measurableEmbedding_torusEmb : MeasurableEmbedding (torusEmb d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe measurableSet_piIocCube).comp
      (UnitAddTorus.measurableEquivPiIoc 0).measurableEmbedding)

theorem torusEmb_apply (z : UnitAddTorus (Fin d)) (i : Fin d) :
    (torusEmb d z) i = (AddCircle.equivIoc 1 0 (z i) : ℝ) :=
  rfl

theorem measurePreserving_torusEmb :
    MeasurePreserving (torusEmb d) volume (volume.restrict (iocCube d)) := by
  have h1 := UnitAddTorus.measurePreserving_equivPiIoc (d := Fin d) 0
  have h2 : MeasurePreserving Subtype.val (Measure.comap Subtype.val (volume : Measure (Fin d → ℝ)))
      (volume.restrict (piIocCube d)) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_piIocCube _⟩
  have hpre : WithLp.toLp 2 ⁻¹' iocCube d = piIocCube d := by
    ext x
    simp [piIocCube, iocCube]
  have h3 :=
    (PiLp.volume_preserving_toLp (Fin d)).restrict_preimage (measurableSet_iocCube (d := d))
  rw [hpre] at h3
  exact h3.comp (h2.comp h1)

/-- Under `torusEmb`, the exponential `e_n` corresponds to the monomial `mFourier n`. -/
theorem e_intVec_torusEmb (n : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    e (intVec n) (torusEmb d z) = UnitAddTorus.mFourier n z := by
  have hz : z = fun i => ((torusEmb d z i : ℝ) : UnitAddCircle) := by
    funext i
    rw [torusEmb_apply, AddCircle.coe_equivIoc]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  conv_rhs => rw [hz]
  simp only [fourier_coe_apply, e, PiLp.inner_apply, ← Complex.exp_sum, intVec]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

theorem iocCube_ae_eq_unitCube : iocCube d =ᵐ[volume] unitCube d := by
  have h := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
    (f := 0) (g := 1)
  have h' := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.preimage_ae_eq h
  have e1 : iocCube d = WithLp.ofLp ⁻¹' (univ.pi fun i => Ioc ((0 : Fin d → ℝ) i) ((1 : Fin d → ℝ) i)) := by
    ext x
    simp [iocCube]
  have e2 : unitCube d = WithLp.ofLp ⁻¹' (Icc (0 : Fin d → ℝ) 1) := by
    ext x
    simp only [unitCube, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, Pi.zero_apply,
      Pi.one_apply]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [e1, e2]
  exact h'

theorem measurableSet_unitCube : MeasurableSet (unitCube d) := by
  have : unitCube d =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' {y | ∀ i, y i ∈ Icc (0 : ℝ) 1} := by
    ext x
    simp [unitCube]
  rw [this]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi' fun _ => measurableSet_Icc)

/-- The exponentials `e_n`, `n ∈ ℤ^d`, form a Riesz basis (an orthonormal basis) of
`L²([0,1]^d)`, in the function-level formulation. -/
theorem isRieszFamily_unitCube :
    IsRieszFamily (volume.restrict (unitCube d)) (fun n : Fin d → ℤ => e (intVec n)) := by
  have h := (isRieszFamily_map_iff measurableEmbedding_torusEmb
    (fun n : Fin d → ℤ => e (intVec n))).2
    (isRieszFamily_torus.congr (funext fun n => funext fun z => (e_intVec_torusEmb n z).symm))
  rw [measurePreserving_torusEmb.map_eq, Measure.restrict_congr_set iocCube_ae_eq_unitCube] at h
  exact h

/-- `{e_ξ}_{ξ ∈ ℤ^d}` is a Riesz basis of exponentials for the unit cube `[0,1]^d`. -/
theorem isRieszBasisOfExponentials_unitCube :
    IsRieszBasisOfExponentials (unitCube d) (range (intVec (d := d))) := by
  rw [isRieszBasisOfExponentials_iff]
  have h := (isRieszFamily_unitCube (d := d)).comp_equiv
    (Equiv.ofInjective _ (intVec_injective (d := d))).symm
  refine h.congr (funext fun ξ => ?_)
  rw [Equiv.apply_ofInjective_symm (intVec_injective (d := d)) ξ]

theorem admits_unitCube : AdmitsRieszBasisOfExponentials (unitCube d) :=
  ⟨_, isRieszBasisOfExponentials_unitCube⟩

/-- The exponentials `e_n`, `n ∈ ℤ^d`, are orthonormal in `L²([0,1]^d)`. -/
theorem integral_unitCube_conj_e_mul_e (m n : Fin d → ℤ) :
    ∫ x in unitCube d, conj (e (intVec m) x) * e (intVec n) x =
      if m = n then 1 else 0 := by
  have hT := measurePreserving_torusEmb (d := d)
  have h1 : ∫ x in iocCube d, conj (e (intVec m) x) * e (intVec n) x =
      ∫ z, conj (UnitAddTorus.mFourier m z) * UnitAddTorus.mFourier n z := by
    rw [← hT.map_eq, measurableEmbedding_torusEmb.integral_map]
    simp only [e_intVec_torusEmb]
  rw [← Measure.restrict_congr_set iocCube_ae_eq_unitCube, h1]
  have := (orthonormal_iff_ite.1 (UnitAddTorus.orthonormal_mFourier (d := Fin d))) m n
  rw [← this, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 m, UnitAddTorus.coeFn_mFourierLp 2 n]
    with z hm hn
  rw [hm, hn, RCLike.inner_apply, mul_comm]

/-! ### General boxes -/

/-- The box `{x | ∀ i, a i ≤ x i ≤ b i}`. -/
def box (a b : Fin d → ℝ) : Set (E^d) := {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

/-- The diagonal linear map `x ↦ (s i * x i)_i`, for `s i ≠ 0`. -/
def diagLinearEquiv (s : Fin d → ℝ) (hs : ∀ i, s i ≠ 0) : (E^d) ≃ₗ[ℝ] (E^d) where
  toFun x := WithLp.toLp 2 (fun i => s i * x i)
  invFun x := WithLp.toLp 2 (fun i => (s i)⁻¹ * x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp; ring
  left_inv x := by ext i; simp [hs i]
  right_inv x := by ext i; simp [hs i]

/-- The diagonal linear map as a continuous linear equivalence. -/
def diagCLE (s : Fin d → ℝ) (hs : ∀ i, s i ≠ 0) : (E^d) ≃L[ℝ] (E^d) :=
  (diagLinearEquiv s hs).toContinuousLinearEquiv

theorem diagCLE_apply (s : Fin d → ℝ) (hs : ∀ i, s i ≠ 0) (x : E^d) (i : Fin d) :
    (diagCLE s hs x) i = s i * x i :=
  rfl

theorem box_eq_preimage (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) :
    box a b = (fun x => diagCLE (fun i => (b i - a i)⁻¹)
      (fun i => inv_ne_zero (sub_pos.2 (hab i)).ne') x +
        WithLp.toLp 2 (fun i => -(a i) * (b i - a i)⁻¹)) ⁻¹' unitCube d := by
  ext x
  simp only [box, unitCube, mem_ofPred_eq, mem_preimage, PiLp.add_apply, diagCLE_apply]
  refine forall_congr' fun i => ?_
  have hpos : 0 < b i - a i := sub_pos.2 (hab i)
  have heq : (b i - a i)⁻¹ * x i + -a i * (b i - a i)⁻¹ = (x i - a i) / (b i - a i) := by
    field_simp
    ring
  rw [heq, div_nonneg_iff, div_le_one hpos]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl ⟨by linarith, hpos.le⟩, by linarith⟩
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨by linarith [h1.1], by linarith⟩
    · exact absurd h1.2 (not_le.2 hpos)

/-- Every box `{x | ∀ i, a i ≤ x i ≤ b i}` with `a i < b i` admits a Riesz basis of
exponentials. -/
theorem admits_box (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) :
    AdmitsRieszBasisOfExponentials {x : E^d | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by
  change AdmitsRieszBasisOfExponentials (box a b)
  rw [box_eq_preimage a b hab]
  exact admits_preimage_affine _ _ admits_unitCube

end RieszBases
