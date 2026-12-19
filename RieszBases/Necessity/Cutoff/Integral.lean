module

public import RieszBases.Necessity.Cutoff.Flow

@[expose] public section

/-!
# Integrating the spectral multipliers

We test against a vector supported in one summand. Fubini then reduces
equality of two operator-valued averages to equality of their scalar
multipliers.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate FourierTransform SchwartzMap ContDiff

noncomputable section

namespace RieszBases.Cutoff

variable {H J A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] [CompleteSpace H] (d : Model H J A) [∀ j, SFinite (d.μ j)]

theorem Model.integral_test {x : H} {y : ℝ → H} {f : ℝ → ℝ → ℂ}
    (hy : ∀ s, d.Acts x (y s) (f s)) (hi : Integrable y)
    (hf : Measurable (Function.uncurry f)) {C : ℝ → ℝ} (hC : Integrable C)
    (hb : ∀ s b, ‖f s b‖ ≤ C s) (j : J) (w : Lp ℂ 2 (d.μ j)) :
    ⟪w, d.V (∫ s, y s) j⟫_ℂ =
      ∫ a, (∫ s, f s (d.b j a)) * ⟪w a, d.V x j a⟫_ℂ ∂ d.μ j := by
  classical
  let z := d.V.symm (lp.single 2 j w)
  have he (v : H) : ⟪w, d.V v j⟫_ℂ = ⟪z,v⟫_ℂ := by
    rw [← d.V.inner_map_map z v]
    simp only [z, d.V.apply_symm_apply, lp.inner_single_left]
  let F (s : ℝ) (a : A) := f s (d.b j a) * ⟪w a, d.V x j a⟫_ℂ
  have hF : Integrable (Function.uncurry F) (volume.prod (d.μ j)) := by
    have hu := L2.integrable_inner (𝕜 := ℂ) w (d.V x j)
    refine (hC.mul_prod hu.norm).mono' ?_ (ae_of_all _ fun p => ?_)
    · have h₁ : Measurable (fun p : ℝ × A => f p.1 (d.b j p.2)) :=
        hf.comp (measurable_fst.prodMk ((d.meas j).comp measurable_snd))
      exact h₁.aestronglyMeasurable.mul
        ((Lp.stronglyMeasurable w).inner (Lp.stronglyMeasurable (d.V x j))
          |>.comp_measurable measurable_snd |>.aestronglyMeasurable)
    · exact (norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _))
  rw [he, ← integral_inner hi]
  calc
    _ = ∫ s, ∫ a, F s a ∂ d.μ j := by
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      rw [← he, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hy s j] with a ha
      rw [ha]
      exact inner_smul_right _ _ _
    _ = _ := by
      rw [integral_integral_swap hF]
      simp_rw [F, integral_mul_const]

theorem Model.integral_eq {x : H} {y z : ℝ → H} {f g : ℝ → ℝ → ℂ}
    (hy : ∀ s, d.Acts x (y s) (f s)) (hi : Integrable y)
    (hf : Measurable (Function.uncurry f)) {C : ℝ → ℝ} (hC : Integrable C)
    (hb : ∀ s b, ‖f s b‖ ≤ C s)
    (hz : ∀ s, d.Acts x (z s) (g s)) (hi' : Integrable z)
    (hg : Measurable (Function.uncurry g)) {D : ℝ → ℝ} (hD : Integrable D)
    (hb' : ∀ s b, ‖g s b‖ ≤ D s)
    (he : ∀ b, (∫ s, f s b) = ∫ s, g s b) :
    (∫ s, y s) = ∫ s, z s := by
  apply d.V.injective
  ext j : 2
  refine ext_inner_left ℂ fun w => ?_
  rw [d.integral_test hy hi hf hC hb, d.integral_test hz hi' hg hD hb']
  simp_rw [he]

theorem smooth_phase_integral {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ g : ℝ → ℂ, Continuous g ∧ Integrable g ∧ ∀ b, f b = ∫ s, g s * phase (s*b) := by
  let v := hc.toSchwartzMap h
  let w := 𝓕 v
  refine ⟨w, w.continuous, w.integrable, ?_⟩
  intro b
  have he : f b = (𝓕⁻ (w : ℝ → ℂ)) b := by
    rw [← SchwartzMap.fourierInv_coe]
    unfold w
    rw [FourierTransform.fourierInv_fourier_eq]
    rfl
  rw [he, Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, phase, RCLike.inner_apply]
  simp only [conj_trivial]
  ring_nf
