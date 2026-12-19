module

public import RieszBases.Necessity.FormBound
public import RieszBases.Box

@[expose] public section

/-!
# From `ℝ^d` to the torus

* `tLift`: the measure-preserving identification of the torus `(ℝ/ℤ)^d` with the centered
  half-open cube `(-1/2, 1/2]^d ⊆ ℝ^d`; `tProj` is the quotient map `ℝ^d → (ℝ/ℤ)^d`.
* `isRieszFamily_torus_of_isRieszBasis`: a Riesz basis of exponentials with integer frequencies
  for a set `K ⊆ (-1/2, 1/2]^d` is a Riesz basis of characters of `L²(tLift⁻¹ K)`.
* `setOf_add_tLift_mem_eq`: for `Ω ⊆ (-1/4, 1/4)^d` and `z ∈ (-1/4, 1/4)^d`, the translate
  `{θ | z + tLift θ ∈ Ω}` is the torus translate `{θ | tProj z + θ ∈ tLift⁻¹ Ω}`.
* `ae_tProj_of_ae`: almost-everywhere statements on the torus pull back to the cube.
-/

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ComplexConjugate ENNReal

noncomputable section

namespace RieszBases

local instance instMeasureSpaceUnitAddCircleTorusTransfer : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {d : ℕ}

local notation "E^" d => EuclideanSpace ℝ (Fin d)

/-- The centered half-open cube `(-1/2, 1/2]^d` in `Fin d → ℝ`, written as in
`UnitAddTorus.measurableEquivPiIoc`. -/
def piCCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Ioc ((fun _ : Fin d => (-1 / 2 : ℝ)) i) ((fun _ : Fin d => (-1 / 2 : ℝ)) i + 1)}

theorem measurableSet_piCCube : MeasurableSet (piCCube d) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

/-- The centered half-open cube `(-1/2, 1/2]^d` in `ℝ^d`. -/
def cCube (d : ℕ) : Set (E^d) := {x | ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (1 / 2)}

theorem measurableSet_cCube : MeasurableSet (cCube d) := by
  have : cCube d = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      {y | ∀ i, y i ∈ Ioc (-1 / 2 : ℝ) (1 / 2)} := by
    ext x
    simp [cCube]
  rw [this]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)

/-- The lift of the torus to the centered cube. -/
def tLift (d : ℕ) : UnitAddTorus (Fin d) → E^d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ∘ Subtype.val ∘
    (UnitAddTorus.measurableEquivPiIoc fun _ : Fin d => (-1 / 2 : ℝ))

theorem tLift_apply (z : UnitAddTorus (Fin d)) (i : Fin d) :
    (tLift d z) i = (AddCircle.equivIoc 1 (-1 / 2) (z i) : ℝ) :=
  rfl

theorem measurableEmbedding_tLift : MeasurableEmbedding (tLift d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe measurableSet_piCCube).comp
      (UnitAddTorus.measurableEquivPiIoc _).measurableEmbedding)

theorem measurePreserving_tLift :
    MeasurePreserving (tLift d) volume (volume.restrict (cCube d)) := by
  have h1 := UnitAddTorus.measurePreserving_equivPiIoc (d := Fin d) fun _ => (-1 / 2 : ℝ)
  have h2 : MeasurePreserving Subtype.val
      (Measure.comap Subtype.val (volume : Measure (Fin d → ℝ)))
      (volume.restrict (piCCube d)) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_piCCube _⟩
  have hpre : WithLp.toLp 2 ⁻¹' cCube d = piCCube d := by
    ext x
    simp only [cCube, piCCube, mem_preimage, mem_ofPred_eq, mem_Ioc]
    constructor
    · intro h i; have := h i; constructor <;> linarith [this.1, this.2]
    · intro h i; have := h i; constructor <;> linarith [this.1, this.2]
  have h3 :=
    (PiLp.volume_preserving_toLp (Fin d)).restrict_preimage (measurableSet_cCube (d := d))
  rw [hpre] at h3
  exact h3.comp (h2.comp h1)

theorem tLift_mem_cCube (z : UnitAddTorus (Fin d)) : tLift d z ∈ cCube d := by
  intro i
  have h := (AddCircle.equivIoc 1 (-1 / 2) (z i)).2
  rw [tLift_apply]
  constructor
  · exact h.1
  · have := h.2; linarith

/-- The quotient map `ℝ^d → (ℝ/ℤ)^d`. -/
def tProj (x : E^d) : UnitAddTorus (Fin d) := fun i => ((x i : ℝ) : UnitAddCircle)

theorem tProj_tLift (z : UnitAddTorus (Fin d)) : tProj (tLift d z) = z := by
  funext i
  simp only [tProj, tLift_apply, AddCircle.coe_equivIoc]

theorem tLift_tProj {x : E^d} (hx : x ∈ cCube d) : tLift d (tProj x) = x := by
  ext i
  rw [tLift_apply]
  have h := hx i
  have h' : x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨h.1, by linarith [h.2]⟩
  exact AddCircle.equivIoc_coe_of_mem h'

theorem tProj_add (x y : E^d) : tProj (x + y) = tProj x + tProj y := by
  funext i
  simp only [tProj, PiLp.add_apply, Pi.add_apply]
  rfl

theorem tLift_zero : tLift d 0 = 0 := by
  have h := tLift_tProj (x := (0 : E^d)) (fun i => ⟨by norm_num, by norm_num⟩)
  have h0 : tProj (0 : E^d) = 0 := by
    funext i
    simp [tProj]
  rwa [h0] at h

/-- Under `tLift`, the exponential `e_n` corresponds to the monomial `mFourier n`. -/
theorem e_intVec_tLift (n : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    e (intVec n) (tLift d z) = UnitAddTorus.mFourier n z := by
  have hz : z = fun i => ((tLift d z i : ℝ) : UnitAddCircle) := by
    funext i
    rw [tLift_apply, AddCircle.coe_equivIoc]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  conv_rhs => rw [hz]
  simp only [fourier_coe_apply, e, PiLp.inner_apply, ← Complex.exp_sum, intVec]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- Points of `ℝ` with the same image in `ℝ/ℤ` and distance `< 1` are equal. -/
theorem eq_of_coe_eq_of_abs_sub_lt_one {x y : ℝ} (h : (x : UnitAddCircle) = (y : UnitAddCircle))
    (hxy : |x - y| < 1) : x = y := by
  have h1 := (QuotientAddGroup.eq).1 h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
  rw [zsmul_eq_mul, mul_one] at hk
  have hk1 : |(k : ℝ)| < 1 := by
    rw [hk, show -x + y = -(x - y) by ring, abs_neg]
    exact hxy
  have hk0 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk1
    rw [abs_lt] at this
    omega
  rw [hk0, Int.cast_zero] at hk
  linarith

/-- For small `Ω` and `z`, translation by `z` in `ℝ^d` and by `tProj z` on the torus agree. -/
theorem setOf_add_tLift_mem_eq {Ω : Set (E^d)} (hΩ : ∀ x ∈ Ω, ∀ i, |x i| < 1 / 4) {z : E^d}
    (hz : ∀ i, |z i| < 1 / 4) :
    {θ | z + tLift d θ ∈ Ω} = {θ | tProj z + θ ∈ tLift d ⁻¹' Ω} := by
  ext θ
  simp only [mem_ofPred_eq, mem_preimage]
  have hθ : tProj z + θ = tProj (z + tLift d θ) := by
    rw [tProj_add, tProj_tLift]
  rw [hθ]
  constructor
  · intro hy
    have hyc : z + tLift d θ ∈ cCube d := fun i => by
      have := hΩ _ hy i
      rw [abs_lt] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    rwa [tLift_tProj hyc]
  · intro hy
    set y := z + tLift d θ with hydef
    set y' := tLift d (tProj y) with hy'def
    have hyy' : y = y' := by
      ext i
      have hproj : tProj y' = tProj y := by rw [hy'def, tProj_tLift]
      have hi := congrFun hproj i
      have h1 := hΩ _ hy i
      have h2 := hz i
      have h3 := tLift_mem_cCube θ i
      refine (eq_of_coe_eq_of_abs_sub_lt_one hi.symm ?_)
      rw [abs_lt] at h1 h2 ⊢
      simp only [hydef, PiLp.add_apply]
      constructor <;> linarith [h3.1, h3.2]
    rw [hyy']
    exact hy

/-- Almost-everywhere statements on the torus pull back to the cube. -/
theorem ae_tProj_of_ae {P : UnitAddTorus (Fin d) → Prop} (h : ∀ᵐ s, P s) :
    ∀ᵐ z : E^d, z ∈ cCube d → P (tProj z) := by
  have h1 : ∀ᵐ x ∂(Measure.map (tLift d) volume), P (tProj x) :=
    measurableEmbedding_tLift.ae_map_iff.2 (by
      filter_upwards [h] with s hs
      rwa [tProj_tLift])
  rw [measurePreserving_tLift.map_eq] at h1
  exact (ae_restrict_iff' measurableSet_cCube).1 h1

/-- A Riesz basis of exponentials with integer frequencies for `K ⊆ (-1/2, 1/2]^d` gives a Riesz
basis of characters of `L²(tLift⁻¹ K)`. -/
theorem isRieszFamily_torus_of_isRieszBasis {K Λ₀ : Set (E^d)} (hKc : K ⊆ cCube d)
    (hK : MeasurableSet K) (h : IsRieszBasisOfExponentials K Λ₀)
    (hZ : ∀ ξ ∈ Λ₀, ∀ j, ∃ n : ℤ, ξ j = n) :
    IsRieszFamily (volume.restrict (tLift d ⁻¹' K))
      (fun n : {n : Fin d → ℤ | intVec n ∈ Λ₀} => ⇑(UnitAddTorus.mFourier (n : Fin d → ℤ))) := by
  rw [isRieszBasisOfExponentials_iff] at h
  -- reindex by integer vectors
  set σ : {n : Fin d → ℤ | intVec n ∈ Λ₀} → Λ₀ := fun n => ⟨intVec n.1, n.2⟩ with hσ
  have hσinj : Function.Injective σ := fun n m hnm =>
    Subtype.ext (intVec_injective (congrArg Subtype.val hnm))
  have hσsurj : Function.Surjective σ := by
    rintro ⟨ξ, hξ⟩
    choose n hn using hZ ξ hξ
    have hξn : intVec n = ξ := by
      ext j
      simp [intVec, hn j]
    exact ⟨⟨n, show intVec n ∈ Λ₀ from hξn ▸ hξ⟩, Subtype.ext hξn⟩
  have h2 := h.comp_equiv (Equiv.ofBijective σ ⟨hσinj, hσsurj⟩)
  have h3 : IsRieszFamily (volume.restrict K)
      (fun n : {n : Fin d → ℤ | intVec n ∈ Λ₀} => e (intVec (n : Fin d → ℤ))) := by
    refine h2.congr ?_
    funext n
    rfl
  -- transport along `tLift`
  have hmap : Measure.map (tLift d) (volume.restrict (tLift d ⁻¹' K)) = volume.restrict K := by
    rw [← Measure.restrict_map measurableEmbedding_tLift.measurable hK,
      measurePreserving_tLift.map_eq, Measure.restrict_restrict hK, inter_eq_left.2 hKc]
  have h4 : IsRieszFamily (Measure.map (tLift d) (volume.restrict (tLift d ⁻¹' K)))
      (fun n : {n : Fin d → ℤ | intVec n ∈ Λ₀} => e (intVec (n : Fin d → ℤ))) := by
    rw [hmap]
    exact h3
  have h5 := (isRieszFamily_map_iff (measurableEmbedding_tLift (d := d))
    (fun n : {n : Fin d → ℤ | intVec n ∈ Λ₀} => e (intVec (n : Fin d → ℤ)))).1 h4
  have h6 : (fun n : {n : Fin d → ℤ | intVec n ∈ Λ₀} => e (intVec (n : Fin d → ℤ)) ∘ tLift d) =
      fun n : {n : Fin d → ℤ | intVec n ∈ Λ₀} => ⇑(UnitAddTorus.mFourier (n : Fin d → ℤ)) := by
    funext n z
    rw [Function.comp_apply]
    exact e_intVec_tLift (n : Fin d → ℤ) z
  rw [h6] at h5
  exact h5

end RieszBases
