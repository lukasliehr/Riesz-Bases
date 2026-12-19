module

public import RieszBases.Spectral.Model
public import RieszBases.RieszFamily

@[expose] public section

/-!
# Spectral projections in the multiplication model

In the model `H ≅ ⨁ₖ L²(μₖ)` of a unitary representation of `ℤ^d`, the spectral projection
`𝟙_S(𝐃)` of a Borel set `S` of the torus is multiplication by `𝟙_S` in every summand.
-/

open MeasureTheory Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

namespace RieszBases

noncomputable local instance instMeasureSpaceUnitAddCircleCalculus : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {d : ℕ}

/-! ### Componentwise contractions on `ℓ²` -/

section LpMap

variable {G : ℕ → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)]

theorem memℓp_map (T : ∀ k, G k →L[ℂ] G k) (hT : ∀ k x, ‖T k x‖ ≤ ‖x‖) (F : lp G 2) :
    Memℓp (fun k => T k (F k)) 2 := by
  refine memℓp_gen' (C := ‖F‖ ^ (2 : ℝ≥0∞).toReal) fun s => ?_
  calc ∑ k ∈ s, ‖T k (F k)‖ ^ (2 : ℝ≥0∞).toReal ≤ ∑ k ∈ s, ‖F k‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_le_sum fun k _ => Real.rpow_le_rpow (norm_nonneg _) (hT k _) (by norm_num)
    _ ≤ ‖F‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow (by norm_num) F s

/-- A componentwise contraction of `ℓ²(G)`. -/
noncomputable def lpMap (T : ∀ k, G k →L[ℂ] G k) (hT : ∀ k x, ‖T k x‖ ≤ ‖x‖) :
    lp G 2 →L[ℂ] lp G 2 :=
  LinearMap.mkContinuous
    { toFun := fun F => ⟨fun k => T k (F k), memℓp_map T hT F⟩
      map_add' := fun F F' => by
        ext k
        show T k ((F + F') k) = T k (F k) + T k (F' k)
        rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c F => by
        ext k
        show T k ((c • F) k) = c • T k (F k)
        rw [lp.coeFn_smul, Pi.smul_apply, map_smul] }
    1 fun F => by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) fun s => ?_
      calc ∑ k ∈ s, ‖T k (F k)‖ ^ (2 : ℝ≥0∞).toReal ≤ ∑ k ∈ s, ‖F k‖ ^ (2 : ℝ≥0∞).toReal :=
            Finset.sum_le_sum fun k _ => Real.rpow_le_rpow (norm_nonneg _) (hT k _) (by norm_num)
        _ ≤ ‖F‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow (by norm_num) F s

theorem lpMap_apply (T : ∀ k, G k →L[ℂ] G k) (hT : ∀ k x, ‖T k x‖ ≤ ‖x‖) (F : lp G 2) (k : ℕ) :
    lpMap T hT F k = T k (F k) := rfl

end LpMap

/-! ### Indicator multipliers and density measures on `L²(μ)` -/

section IndL2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem norm_indicator_one_le (B : Set α) (a : α) : ‖B.indicator (1 : α → ℂ) a‖ ≤ 1 := by
  by_cases h : a ∈ B <;> simp [h]

variable (μ) in
/-- Multiplication by `𝟙_B` on `L²(μ)` (zero if `B` is not measurable). -/
noncomputable def indL2 (B : Set α) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  classical
  exact if hB : MeasurableSet B then
    mulL2 μ (B.indicator 1) (measurable_one.indicator hB) 1 (norm_indicator_one_le B) else 0

theorem indL2_of_measurableSet {B : Set α} (hB : MeasurableSet B) :
    indL2 μ B = mulL2 μ (B.indicator 1) (measurable_one.indicator hB) 1
      (norm_indicator_one_le B) := by
  rw [indL2, dite_eq_left hB]

theorem coeFn_indL2 {B : Set α} (hB : MeasurableSet B) (F : Lp ℂ 2 μ) :
    indL2 μ B F =ᵐ[μ] fun a => B.indicator 1 a * F a := by
  rw [indL2_of_measurableSet hB]
  exact coeFn_mulL2 μ _ _ _ _ F

theorem indicator_one_mul_indicator_one (B C : Set α) (a : α) :
    B.indicator (1 : α → ℂ) a * C.indicator 1 a = (B ∩ C).indicator 1 a := by
  by_cases hB : a ∈ B <;> by_cases hC : a ∈ C <;> simp [hB, hC]

theorem indL2_indL2 {B C : Set α} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (F : Lp ℂ 2 μ) : indL2 μ B (indL2 μ C F) = indL2 μ (B ∩ C) F := by
  refine Lp.ext ?_
  filter_upwards [coeFn_indL2 hB (indL2 μ C F), coeFn_indL2 hC F,
    coeFn_indL2 (hB.inter hC) F] with a h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, indicator_one_mul_indicator_one]

theorem conj_indicator_one (B : Set α) (a : α) :
    conj (B.indicator (1 : α → ℂ) a) = B.indicator 1 a := by
  by_cases hB : a ∈ B <;> simp [hB]

theorem inner_indL2_left {B : Set α} (hB : MeasurableSet B) (F G : Lp ℂ 2 μ) :
    ⟪indL2 μ B F, G⟫_ℂ = ⟪F, indL2 μ B G⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indL2 hB F, coeFn_indL2 hB G] with a h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_indicator_one]
  ring

theorem norm_indL2_le (B : Set α) (F : Lp ℂ 2 μ) : ‖indL2 μ B F‖ ≤ ‖F‖ := by
  by_cases hB : MeasurableSet B
  · refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_indL2 hB F] with a h1
    rw [h1, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_indicator_one_le B a)
  · rw [indL2, dite_eq_right hB]
    simp

theorem isStarProjection_indL2 {B : Set α} (hB : MeasurableSet B) :
    IsStarProjection (indL2 μ B) where
  isIdempotentElem := by
    ext1 F
    change indL2 μ B (indL2 μ B F) = indL2 μ B F
    rw [indL2_indL2 hB hB, Set.inter_self]
  isSelfAdjoint := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun F G =>
    inner_indL2_left hB F G

/-- The finite measure `|F|² μ`. -/
noncomputable def densMeasure (F : Lp ℂ 2 μ) : Measure α :=
  μ.withDensity fun a => ((‖F a‖ ^ 2).toNNReal : ℝ≥0∞)

theorem integrable_norm_sq_Lp (F : Lp ℂ 2 μ) : Integrable (fun a => ‖F a‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)

instance (F : Lp ℂ 2 μ) : IsFiniteMeasure (densMeasure F) :=
  isFiniteMeasure_withDensity_ofReal (integrable_norm_sq_Lp F).2

theorem measurable_norm_sq_toNNReal (F : Lp ℂ 2 μ) :
    Measurable fun a => (‖F a‖ ^ 2).toNNReal :=
  ((Lp.stronglyMeasurable F).measurable.norm.pow_const 2).real_toNNReal

theorem integral_densMeasure (F : Lp ℂ 2 μ) (g : α → ℂ) :
    ∫ a, g a ∂(densMeasure F) = ∫ a, ((‖F a‖ ^ 2 : ℝ) : ℂ) * g a ∂μ := by
  rw [densMeasure, integral_withDensity_eq_integral_smul (measurable_norm_sq_toNNReal F)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), Complex.real_smul]

theorem inner_mulL2_self (F : Lp ℂ 2 μ) {ψ : α → ℂ} (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ a, ‖ψ a‖ ≤ C) : ⟪F, mulL2 μ ψ hψ C hC F⟫_ℂ = ∫ a, ψ a ∂(densMeasure F) := by
  rw [integral_densMeasure, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2 μ ψ hψ C hC F] with a h1
  rw [h1, RCLike.inner_apply, mul_assoc, RCLike.mul_conj, mul_comm]
  congr 1
  simp

theorem densMeasure_univ (F : Lp ℂ 2 μ) : densMeasure F Set.univ = ENNReal.ofReal (‖F‖ ^ 2) := by
  rw [densMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    L2_norm_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_Lp F)
      (ae_of_all _ fun a => sq_nonneg _)]
  rfl

end IndL2

/-! ### Characters of the torus -/

theorem eq_zero_of_forall_mFourier_eq_one {θ : UnitAddTorus (Fin d)}
    (h : ∀ n, mFourier n θ = 1) : θ = 0 := by
  classical
  funext j
  have h1 := h (Pi.single j 1)
  have h0 : mFourier (Pi.single j 1) (0 : UnitAddTorus (Fin d)) = 1 := by
    rw [mFourier_single, fourier_one]
    simp
  rw [mFourier_single, fourier_one] at h1 h0
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (h1.trans h0.symm))

/-! ### Spectral projections and spectral measures in the model -/

namespace UnitaryRepZd

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : UnitaryRepZd d H) [TopologicalSpace.SeparableSpace H]

/-- Componentwise multiplication by `𝟙_B` in the model. -/
noncomputable def specL (B : Set (UnitAddTorus (Fin d))) :
    lp (fun k => Lp ℂ 2 (R.modelMeasure k)) 2 →L[ℂ] lp (fun k => Lp ℂ 2 (R.modelMeasure k)) 2 :=
  lpMap (fun k => indL2 (R.modelMeasure k) B) fun _ F => norm_indL2_le B F

/-- The spectral projection `𝟙_B(𝐃)`. -/
noncomputable def spec (B : Set (UnitAddTorus (Fin d))) : H →L[ℂ] H :=
  R.modelV.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L R.specL B ∘L
    R.modelV.toContinuousLinearEquiv.toContinuousLinearMap

theorem spec_apply (B : Set (UnitAddTorus (Fin d))) (y : H) :
    R.spec B y = R.modelV.symm (R.specL B (R.modelV y)) := rfl

theorem modelV_spec (B : Set (UnitAddTorus (Fin d))) (y : H) :
    R.modelV (R.spec B y) = R.specL B (R.modelV y) := by
  rw [spec_apply, LinearIsometryEquiv.apply_symm_apply]

theorem specL_apply (B : Set (UnitAddTorus (Fin d))) (F : lp (fun k => Lp ℂ 2 (R.modelMeasure k)) 2)
    (k : ℕ) : R.specL B F k = indL2 (R.modelMeasure k) B (F k) := rfl

theorem inner_spec_left {B : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B) (x y : H) :
    ⟪R.spec B x, y⟫_ℂ = ⟪x, R.spec B y⟫_ℂ := by
  rw [← R.modelV.inner_map_map (R.spec B x), ← R.modelV.inner_map_map x (R.spec B y),
    modelV_spec, modelV_spec, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext k
  exact inner_indL2_left hB _ _

theorem spec_spec {B C : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (y : H) : R.spec B (R.spec C y) = R.spec (B ∩ C) y := by
  apply R.modelV.injective
  rw [modelV_spec, modelV_spec, modelV_spec]
  refine lp.ext (funext fun k => ?_)
  exact indL2_indL2 hB hC _

theorem isStarProjection_spec {B : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B) :
    IsStarProjection (R.spec B) where
  isIdempotentElem := by
    ext y
    change R.spec B (R.spec B y) = R.spec B y
    rw [R.spec_spec hB hB, Set.inter_self]
  isSelfAdjoint := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y =>
    R.inner_spec_left hB x y

theorem spec_mul_spec_of_subset {B C : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hBC : B ⊆ C) : R.spec B * R.spec C = R.spec B := by
  ext y
  change R.spec B (R.spec C y) = R.spec B y
  rw [R.spec_spec hB hC, Set.inter_eq_left.2 hBC]

open Classical in
/-- Invariant vectors have spectral measure at `0`. -/
theorem spec_of_invariant {y : H} (hy : ∀ n, R.S n y = y) {B : Set (UnitAddTorus (Fin d))}
    (hB : MeasurableSet B) :
    R.spec B y = if (0 : UnitAddTorus (Fin d)) ∈ B then y else 0 := by
  apply R.modelV.injective
  rw [modelV_spec]
  refine lp.ext (funext fun k => ?_)
  change indL2 (R.modelMeasure k) B (R.modelV y k) = R.modelV (if (0 : UnitAddTorus (Fin d)) ∈ B then y else 0) k
  set F := R.modelV y k with hF
  have hinv : ∀ n, charOp (R.modelMeasure k) n F = F := by
    intro n
    rw [hF, ← R.modelV_S, hy n]
  have hae : ∀ᵐ θ ∂(R.modelMeasure k), ∀ n, mFourier n θ * F θ = F θ := by
    rw [ae_all_iff]
    intro n
    have h1 := coeFn_mulL2 (R.modelMeasure k) (mFourier n) (mFourier n).continuous.measurable 1
      (fun θ => (norm_mFourier_apply n θ).le) F
    have h2 : charOp (R.modelMeasure k) n F =ᵐ[R.modelMeasure k] F := by rw [hinv n]
    filter_upwards [h1, h2] with θ h1 h2
    rw [← h1]
    exact h2
  by_cases h0 : (0 : UnitAddTorus (Fin d)) ∈ B
  · rw [ite_eq_left h0]
    refine Lp.ext ?_
    filter_upwards [coeFn_indL2 hB F, hae] with θ h1 h2
    rw [h1]
    by_cases hθ : θ = 0
    · rw [hθ, Set.indicator_of_mem h0, Pi.one_apply, one_mul]
    · have hF0 : F θ = 0 := by
        by_contra hne
        exact hθ (eq_zero_of_forall_mFourier_eq_one fun n =>
          (mul_left_inj' hne).1 ((h2 n).trans (one_mul _).symm))
      rw [hF0, mul_zero]
  · rw [ite_eq_right h0, LinearIsometryEquiv.map_zero]
    change indL2 (R.modelMeasure k) B F = 0
    refine Lp.ext ?_
    filter_upwards [coeFn_indL2 hB F, hae, Lp.coeFn_zero ℂ 2 (R.modelMeasure k)] with θ h1 h2 h3
    rw [h1, h3]
    by_cases hθ : θ = 0
    · rw [hθ, Set.indicator_of_notMem h0, zero_mul]; rfl
    · have hF0 : F θ = 0 := by
        by_contra hne
        exact hθ (eq_zero_of_forall_mFourier_eq_one fun n =>
          (mul_left_inj' hne).1 ((h2 n).trans (one_mul _).symm))
      rw [hF0, mul_zero]; rfl

/-- The spectral measure of `y`. -/
noncomputable def spMeasure (y : H) : Measure (UnitAddTorus (Fin d)) :=
  Measure.sum fun k => densMeasure (R.modelV y k)

theorem spMeasure_univ (y : H) : R.spMeasure y Set.univ = ENNReal.ofReal (‖y‖ ^ 2) := by
  rw [spMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [densMeasure_univ]
  have h := lp.hasSum_norm (p := 2) (by norm_num) (R.modelV y)
  have h2 : HasSum (fun k => ‖R.modelV y k‖ ^ 2) (‖y‖ ^ 2) := by
    simpa [LinearIsometryEquiv.norm_map, Real.rpow_two] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) h2.summable, h2.tsum_eq]

instance (y : H) : IsFiniteMeasure (R.spMeasure y) :=
  ⟨by rw [spMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

theorem integral_spMeasure (y : H) {ψ : UnitAddTorus (Fin d) → ℂ} (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ θ, ‖ψ θ‖ ≤ C) :
    ∫ θ, ψ θ ∂(R.spMeasure y) =
      ∑' k, ⟪R.modelV y k, mulL2 (R.modelMeasure k) ψ hψ C hC (R.modelV y k)⟫_ℂ := by
  have hint : Integrable ψ (R.spMeasure y) :=
    (integrable_const C).mono' hψ.aestronglyMeasurable (ae_of_all _ hC)
  rw [spMeasure] at hint ⊢
  rw [integral_sum_measure hint]
  congr 1
  funext k
  rw [inner_mulL2_self]

theorem inner_spec_self {B : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B) (y : H) :
    ⟪y, R.spec B y⟫_ℂ = ((R.spMeasure y).real B : ℂ) := by
  have h1 : ∫ θ, B.indicator (1 : UnitAddTorus (Fin d) → ℂ) θ ∂(R.spMeasure y) =
      ((R.spMeasure y).real B : ℂ) := by
    rw [integral_indicator hB]
    simp only [Pi.one_apply]
    rw [setIntegral_const, Complex.real_smul, mul_one]
  rw [← h1, integral_spMeasure R y (measurable_one.indicator hB) (norm_indicator_one_le B),
    ← R.modelV.inner_map_map, modelV_spec, lp.inner_eq_tsum]
  congr 1
  funext k
  rw [specL_apply, indL2_of_measurableSet hB]

theorem inner_S_self (n : Fin d → ℤ) (y : H) :
    ⟪y, R.S n y⟫_ℂ = ∫ θ, mFourier n θ ∂(R.spMeasure y) := by
  rw [integral_spMeasure R y (mFourier n).continuous.measurable
      (fun θ => (norm_mFourier_apply n θ).le), ← R.modelV.inner_map_map, lp.inner_eq_tsum]
  congr 1
  funext k
  rw [modelV_S]
  rfl

theorem norm_spec_sq {B : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B) (y : H) :
    ‖R.spec B y‖ ^ 2 = (R.spMeasure y).real B := by
  have h := R.inner_spec_self hB y
  have h2 : ⟪y, R.spec B y⟫_ℂ = ⟪R.spec B y, R.spec B y⟫_ℂ := by
    rw [R.inner_spec_left hB, R.spec_spec hB hB, Set.inter_self]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← h2, h]
  simp

/-- Strong continuity of the spectral projections under pointwise convergence of indicators. -/
theorem tendsto_spec {S : ℕ → Set (UnitAddTorus (Fin d))} {T : Set (UnitAddTorus (Fin d))}
    (hS : ∀ n, MeasurableSet (S n)) (hT : MeasurableSet T)
    (hlim : ∀ θ, ∀ᶠ n in atTop, (θ ∈ S n ↔ θ ∈ T)) (y : H) :
    Tendsto (fun n => R.spec (S n) y) atTop (𝓝 (R.spec T y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm1 : Tendsto (fun n => (R.spMeasure y).real (S n)) atTop (𝓝 ((R.spMeasure y).real T)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop (R.spMeasure y) hS hlim)
  have hlim2 : ∀ θ, ∀ᶠ n in atTop, (θ ∈ S n ∩ T ↔ θ ∈ T) := by
    intro θ
    filter_upwards [hlim θ] with n hn
    exact ⟨fun h => h.2, fun h => ⟨hn.2 h, h⟩⟩
  have hm2 : Tendsto (fun n => (R.spMeasure y).real (S n ∩ T)) atTop
      (𝓝 ((R.spMeasure y).real T)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop (R.spMeasure y)
        (fun n => (hS n).inter hT) hlim2)
  have hsq : ∀ n, ‖R.spec (S n) y - R.spec T y‖ ^ 2 =
      (R.spMeasure y).real (S n) - 2 * (R.spMeasure y).real (S n ∩ T) +
        (R.spMeasure y).real T := by
    intro n
    have hcross : ⟪R.spec (S n) y, R.spec T y⟫_ℂ = ((R.spMeasure y).real (S n ∩ T) : ℂ) := by
      rw [R.inner_spec_left (hS n), R.spec_spec (hS n) hT, R.inner_spec_self ((hS n).inter hT)]
    rw [@norm_sub_sq ℂ, R.norm_spec_sq (hS n), R.norm_spec_sq hT, hcross]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
  have hsq_lim : Tendsto (fun n => ‖R.spec (S n) y - R.spec T y‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq]
    have := (hm1.sub (hm2.const_mul 2)).add (tendsto_const_nhds (x := (R.spMeasure y).real T))
    convert this using 2
    ring
  have h := hsq_lim.sqrt
  simp only [Real.sqrt_zero] at h
  refine h.congr fun n => ?_
  exact Real.sqrt_sq (norm_nonneg _)

end UnitaryRepZd

end RieszBases
