module

public import RieszBases.Spectral.Calculus

@[expose] public section

/-!
# Uniqueness of spectral measures and consequences

* `measure_eq_of_fourier_eq`: finite measures on the torus are determined by their Fourier
  coefficients;
* `combo_real_eq_of_fourier_eq`: the same for the combinations `μ₀ - μ₁ + i (μ₂ - μ₃)` that appear
  in polarization;
* `UnitaryRepZd.spMeasure_eq_of_fourier`: identification of spectral measures;
* `UnitaryRepZd.spec_empty`, `spec_union`: the spectral projections are additive;
* `UnitaryRepZd.spec_commute`: an operator commuting with the representation commutes with all
  spectral projections;
* `UnitaryRepZd.S_eq_smul_of_spec_eq`: vectors in the range of a spectral projection supported on a
  level set of a character are eigenvectors.
-/

open MeasureTheory Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

namespace RieszBases

variable {N : ℕ}

theorem integrable_of_continuous_torus (μ : Measure (UnitAddTorus (Fin N))) [IsFiniteMeasure μ]
    {g : UnitAddTorus (Fin N) → ℂ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Fourier uniqueness** for finite measures on the torus. -/
theorem measure_eq_of_fourier_eq {μ ν : Measure (UnitAddTorus (Fin N))} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ k, ∫ θ, mFourier k θ ∂μ = ∫ θ, mFourier k θ ∂ν) : μ = ν := by
  -- the functional `g ↦ ∫ g dμ - ∫ g dν` on `C(𝕋^N, ℂ)`
  let Φ : C(UnitAddTorus (Fin N), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ θ, g θ ∂μ - ∫ θ, g θ ∂ν
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply]
        rw [integral_add (integrable_of_continuous_torus μ f.continuous)
          (integrable_of_continuous_torus μ g.continuous),
          integral_add (integrable_of_continuous_torus ν f.continuous)
          (integrable_of_continuous_torus ν g.continuous)]
        ring
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [integral_const_mul, integral_const_mul]
        ring }
  have hbound : ∀ g : C(UnitAddTorus (Fin N), ℂ),
      ‖Φ g‖ ≤ (μ.real Set.univ + ν.real Set.univ) * ‖g‖ := by
    intro g
    change ‖(∫ θ, g θ ∂μ) - ∫ θ, g θ ∂ν‖ ≤ _
    have h1 : ‖∫ θ, g θ ∂μ‖ ≤ ‖g‖ * μ.real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun θ => g.norm_coe_le_norm θ)
    have h2 : ‖∫ θ, g θ ∂ν‖ ≤ ‖g‖ * ν.real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun θ => g.norm_coe_le_norm θ)
    calc ‖(∫ θ, g θ ∂μ) - ∫ θ, g θ ∂ν‖ ≤ ‖∫ θ, g θ ∂μ‖ + ‖∫ θ, g θ ∂ν‖ := norm_sub_le _ _
      _ ≤ _ := by nlinarith
  have hcont : Continuous Φ := (Φ.mkContinuous _ hbound).continuous
  have hker : Submodule.span ℂ (Set.range (mFourier (d := Fin N))) ≤ LinearMap.ker Φ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show ∫ θ, mFourier k θ ∂μ - ∫ θ, mFourier k θ ∂ν = 0
    rw [h k, sub_self]
  have hclosed : IsClosed (LinearMap.ker Φ : Set C(UnitAddTorus (Fin N), ℂ)) :=
    isClosed_eq hcont continuous_const
  have htop : LinearMap.ker Φ = ⊤ := by
    have := Submodule.topologicalClosure_minimal _ hker hclosed
    rw [span_mFourier_closure_eq_top] at this
    exact eq_top_iff.2 this
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  set g : C(UnitAddTorus (Fin N), ℂ) :=
    ⟨fun θ => (f θ : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ with hg
  have hg0 : Φ g = 0 := by rw [← LinearMap.mem_ker, htop]; trivial
  change ∫ θ, (g θ) ∂μ - ∫ θ, g θ ∂ν = 0 at hg0
  have e1 : ∫ θ, g θ ∂μ = ((∫ θ, f θ ∂μ : ℝ) : ℂ) := integral_complex_ofReal
  have e2 : ∫ θ, g θ ∂ν = ((∫ θ, f θ ∂ν : ℝ) : ℂ) := integral_complex_ofReal
  rw [e1, e2, sub_eq_zero] at hg0
  exact_mod_cast hg0

theorem integral_mFourier_neg (μ : Measure (UnitAddTorus (Fin N))) (k : Fin N → ℤ) :
    ∫ θ, mFourier (-k) θ ∂μ = conj (∫ θ, mFourier k θ ∂μ) := by
  rw [← integral_conj]
  congr 1
  funext θ
  exact mFourier_neg

/-- Uniqueness for the combinations `μ₀ - μ₁ + i (μ₂ - μ₃)` of finite measures. -/
theorem combo_real_eq_of_fourier_eq {μ₀ μ₁ μ₂ μ₃ ν₀ ν₁ ν₂ ν₃ : Measure (UnitAddTorus (Fin N))}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃]
    [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃]
    (h : ∀ k, (∫ θ, mFourier k θ ∂μ₀) - (∫ θ, mFourier k θ ∂μ₁) +
        Complex.I * ((∫ θ, mFourier k θ ∂μ₂) - ∫ θ, mFourier k θ ∂μ₃) =
      (∫ θ, mFourier k θ ∂ν₀) - (∫ θ, mFourier k θ ∂ν₁) +
        Complex.I * ((∫ θ, mFourier k θ ∂ν₂) - ∫ θ, mFourier k θ ∂ν₃))
    (B : Set (UnitAddTorus (Fin N))) :
    ((μ₀.real B - μ₁.real B : ℝ) : ℂ) + Complex.I * ((μ₂.real B - μ₃.real B : ℝ) : ℂ) =
      ((ν₀.real B - ν₁.real B : ℝ) : ℂ) + Complex.I * ((ν₂.real B - ν₃.real B : ℝ) : ℂ) := by
  set F : Measure (UnitAddTorus (Fin N)) → (Fin N → ℤ) → ℂ := fun m k => ∫ θ, mFourier k θ ∂m
    with hF
  have hconj : ∀ k, F μ₀ k - F μ₁ k - Complex.I * (F μ₂ k - F μ₃ k) =
      F ν₀ k - F ν₁ k - Complex.I * (F ν₂ k - F ν₃ k) := by
    intro k
    have h1 := congrArg conj (h (-k))
    simp only [map_add, map_sub, map_mul, Complex.conj_I, integral_mFourier_neg,
      Complex.conj_conj] at h1
    simp only [hF]
    linear_combination h1
  have hre : ∀ k, F (μ₀ + ν₁) k = F (ν₀ + μ₁) k := by
    intro k
    have e1 := h k
    have e2 := hconj k
    simp only [hF] at e1 e2 ⊢
    rw [integral_add_measure (integrable_of_continuous_torus _ (mFourier k).continuous)
        (integrable_of_continuous_torus _ (mFourier k).continuous),
      integral_add_measure (integrable_of_continuous_torus _ (mFourier k).continuous)
        (integrable_of_continuous_torus _ (mFourier k).continuous)]
    linear_combination (e1 + e2) / 2
  have him : ∀ k, F (μ₂ + ν₃) k = F (ν₂ + μ₃) k := by
    intro k
    have e1 := h k
    have e2 := hconj k
    simp only [hF] at e1 e2 ⊢
    rw [integral_add_measure (integrable_of_continuous_torus _ (mFourier k).continuous)
        (integrable_of_continuous_torus _ (mFourier k).continuous),
      integral_add_measure (integrable_of_continuous_torus _ (mFourier k).continuous)
        (integrable_of_continuous_torus _ (mFourier k).continuous)]
    have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have : (2 * Complex.I) * ((∫ θ, mFourier k θ ∂μ₂ + ∫ θ, mFourier k θ ∂ν₃) -
        (∫ θ, mFourier k θ ∂ν₂ + ∫ θ, mFourier k θ ∂μ₃)) = 0 := by
      linear_combination e1 - e2
    have := (mul_eq_zero.1 this).resolve_left hI
    linear_combination this
  have m1 := measure_eq_of_fourier_eq hre
  have m2 := measure_eq_of_fourier_eq him
  have r1 : μ₀.real B + ν₁.real B = ν₀.real B + μ₁.real B := by
    have := congrArg (fun m : Measure (UnitAddTorus (Fin N)) => m.real B) m1
    simpa [measureReal_add_apply] using this
  have r2 : μ₂.real B + ν₃.real B = ν₂.real B + μ₃.real B := by
    have := congrArg (fun m : Measure (UnitAddTorus (Fin N)) => m.real B) m2
    simpa [measureReal_add_apply] using this
  have r1' : μ₀.real B - μ₁.real B = ν₀.real B - ν₁.real B := by linarith
  have r2' : μ₂.real B - μ₃.real B = ν₂.real B - ν₃.real B := by linarith
  rw [r1', r2']

section IndL2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem indL2_empty : indL2 μ (∅ : Set α) = 0 := by
  ext1 F
  rw [_root_.zero_apply]
  refine Lp.ext ?_
  filter_upwards [coeFn_indL2 MeasurableSet.empty F, Lp.coeFn_zero ℂ 2 μ] with a h1 h2
  rw [h1, h2, Set.indicator_empty, Pi.zero_apply, zero_mul]

theorem indL2_union {B C : Set α} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hBC : Disjoint B C) (F : Lp ℂ 2 μ) :
    indL2 μ (B ∪ C) F = indL2 μ B F + indL2 μ C F := by
  refine Lp.ext ?_
  filter_upwards [coeFn_indL2 (hB.union hC) F, coeFn_indL2 hB F, coeFn_indL2 hC F,
    Lp.coeFn_add (indL2 μ B F) (indL2 μ C F)] with a h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, Set.indicator_union_of_disjoint hBC, add_mul]

end IndL2

namespace UnitaryRepZd

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (R : UnitaryRepZd N H)

/-- Identification of spectral measures by their Fourier coefficients. -/
theorem spMeasure_eq_of_fourier (y : H) {μ : Measure (UnitAddTorus (Fin N))} [IsFiniteMeasure μ]
    (h : ∀ k, ⟪y, R.S k y⟫_ℂ = ∫ θ, mFourier k θ ∂μ) : R.spMeasure y = μ :=
  measure_eq_of_fourier_eq fun k => by rw [← R.inner_S_self, h]

theorem spec_empty : R.spec ∅ = 0 := by
  ext y
  rw [spec_apply, _root_.zero_apply]
  have h0 : R.specL ∅ (R.modelV y) = 0 := by
    refine lp.ext (funext fun k => ?_)
    rw [specL_apply, indL2_empty, _root_.zero_apply]
    rfl
  rw [h0, _root_.map_zero]
theorem spec_union {B C : Set (UnitAddTorus (Fin N))} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hBC : Disjoint B C) : R.spec (B ∪ C) = R.spec B + R.spec C := by
  ext y
  apply R.modelV.injective
  rw [_root_.add_apply, LinearIsometryEquiv.map_add, modelV_spec, modelV_spec,
    modelV_spec]
  refine lp.ext (funext fun k => ?_)
  rw [specL_apply, lp.coeFn_add, Pi.add_apply, specL_apply, specL_apply, indL2_union hB hC hBC]

theorem inner_spec_self' {B : Set (UnitAddTorus (Fin N))} (hB : MeasurableSet B) (z : H) :
    ⟪R.spec B z, z⟫_ℂ = ((R.spMeasure z).real B : ℂ) := by
  rw [R.inner_spec_left hB, R.inner_spec_self hB]

theorem inner_S_self' (k : Fin N → ℤ) (z : H) :
    ⟪R.S (-k) z, z⟫_ℂ = ∫ θ, mFourier k θ ∂(R.spMeasure z) := by
  rw [R.inner_S_left, neg_neg, R.inner_S_self]

/-- An operator commuting with the representation commutes with its spectral projections. -/
theorem spec_commute {A : H →L[ℂ] H} (hA : ∀ k, A ∘L R.S k = R.S k ∘L A)
    {B : Set (UnitAddTorus (Fin N))} (hB : MeasurableSet B) :
    A ∘L R.spec B = R.spec B ∘L A := by
  have hA' : ∀ k z, A (R.S k z) = R.S k (A z) := fun k z =>
    congrArg (fun T : H →L[ℂ] H => T z) (hA k)
  ext x
  refine ext_inner_right ℂ fun y => ?_
  simp only [ContinuousLinearMap.comp_apply]
  set Ad := ContinuousLinearMap.adjoint A with hAd
  have hR : ⟪R.spec B (A x), y⟫_ℂ =
      (⟪R.spec B (y + A x), y + A x⟫_ℂ - ⟪R.spec B (y - A x), y - A x⟫_ℂ +
        Complex.I * ⟪R.spec B (y + Complex.I • A x), y + Complex.I • A x⟫_ℂ -
        Complex.I * ⟪R.spec B (y - Complex.I • A x), y - Complex.I • A x⟫_ℂ) / 4 :=
    inner_map_polarization (R.spec B).toLinearMap y (A x)
  have hL : ⟪R.spec B x, Ad y⟫_ℂ =
      (⟪R.spec B (Ad y + x), Ad y + x⟫_ℂ - ⟪R.spec B (Ad y - x), Ad y - x⟫_ℂ +
        Complex.I * ⟪R.spec B (Ad y + Complex.I • x), Ad y + Complex.I • x⟫_ℂ -
        Complex.I * ⟪R.spec B (Ad y - Complex.I • x), Ad y - Complex.I • x⟫_ℂ) / 4 :=
    inner_map_polarization (R.spec B).toLinearMap (Ad y) x
  have hLeq : ⟪A (R.spec B x), y⟫_ℂ = ⟪R.spec B x, Ad y⟫_ℂ := by
    rw [hAd, ← ContinuousLinearMap.adjoint_inner_right]
  rw [hLeq, hL, hR]
  simp only [R.inner_spec_self' hB]
  have key := combo_real_eq_of_fourier_eq
    (μ₀ := R.spMeasure (Ad y + x)) (μ₁ := R.spMeasure (Ad y - x))
    (μ₂ := R.spMeasure (Ad y + Complex.I • x)) (μ₃ := R.spMeasure (Ad y - Complex.I • x))
    (ν₀ := R.spMeasure (y + A x)) (ν₁ := R.spMeasure (y - A x))
    (ν₂ := R.spMeasure (y + Complex.I • A x)) (ν₃ := R.spMeasure (y - Complex.I • A x))
    (fun k => by
      simp only [← R.inner_S_self']
      have p1 : ⟪R.S (-k) x, Ad y⟫_ℂ =
          (⟪R.S (-k) (Ad y + x), Ad y + x⟫_ℂ - ⟪R.S (-k) (Ad y - x), Ad y - x⟫_ℂ +
            Complex.I * ⟪R.S (-k) (Ad y + Complex.I • x), Ad y + Complex.I • x⟫_ℂ -
            Complex.I * ⟪R.S (-k) (Ad y - Complex.I • x), Ad y - Complex.I • x⟫_ℂ) / 4 :=
        inner_map_polarization (R.S (-k)).toLinearMap (Ad y) x
      have p2 : ⟪R.S (-k) (A x), y⟫_ℂ =
          (⟪R.S (-k) (y + A x), y + A x⟫_ℂ - ⟪R.S (-k) (y - A x), y - A x⟫_ℂ +
            Complex.I * ⟪R.S (-k) (y + Complex.I • A x), y + Complex.I • A x⟫_ℂ -
            Complex.I * ⟪R.S (-k) (y - Complex.I • A x), y - Complex.I • A x⟫_ℂ) / 4 :=
        inner_map_polarization (R.S (-k)).toLinearMap y (A x)
      have e : ⟪R.S (-k) x, Ad y⟫_ℂ = ⟪R.S (-k) (A x), y⟫_ℂ := by
        rw [hAd, ContinuousLinearMap.adjoint_inner_right, hA']
      linear_combination (4 : ℂ) * (-p1 + p2 + e)) B
  push_cast at key ⊢
  linear_combination key / 4

/-- Vectors in the range of a spectral projection supported on a level set of a character are
eigenvectors. -/
theorem S_eq_smul_of_spec_eq {B : Set (UnitAddTorus (Fin N))} (hB : MeasurableSet B) {x : H}
    (hx : R.spec B x = x) {k : Fin N → ℤ} {c : ℂ} (hc : ‖c‖ = 1)
    (hBk : ∀ θ ∈ B, mFourier k θ = c) : R.S k x = c • x := by
  set σ := R.spMeasure x with hσ
  have hcompl : σ Bᶜ = 0 := by
    have h1 : R.spec Bᶜ x = 0 := by
      conv_lhs => rw [← hx]
      rw [R.spec_spec hB.compl hB, Set.compl_inter_self, R.spec_empty, _root_.zero_apply]
    have h2 := R.norm_spec_sq hB.compl x
    rw [h1, norm_zero] at h2
    have h3 : σ.real Bᶜ = 0 := by rw [hσ, ← h2]; ring
    exact (measureReal_eq_zero_iff (measure_ne_top σ Bᶜ)).1 h3
  have hrestrict : σ.restrict B = σ := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hcompl)
  have hσB : σ.real B = ‖x‖ ^ 2 := by
    have := R.norm_spec_sq hB x
    rw [hx] at this
    rw [hσ]; exact this.symm
  have hint : ⟪x, R.S k x⟫_ℂ = c * ‖x‖ ^ 2 := by
    rw [R.inner_S_self, ← hσ, ← hrestrict, setIntegral_congr_fun hB hBk, setIntegral_const,
      Complex.real_smul, hσB]
    push_cast
    ring
  have hinner : ⟪R.S k x, c • x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm, hint, map_mul, map_pow, Complex.conj_ofReal,
      ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    push_cast
    ring
  have hsq : ‖R.S k x - c • x‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, R.norm_map, norm_smul, hc, one_mul, hinner, RCLike.re_to_complex,
      Complex.ofReal_re]
    ring
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
  exact hsq

end UnitaryRepZd

end RieszBases
