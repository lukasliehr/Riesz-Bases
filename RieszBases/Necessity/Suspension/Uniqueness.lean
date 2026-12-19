module

public import RieszBases.Necessity.Suspension.Cuts
public import RieszBases.Necessity.Suspension.Tail

@[expose] public section

/-!
# Uniqueness for finite measures on the mixed spectrum

Shrinking the leading coordinates before taking the quotient gives a
sequence of ordinary torus problems. Every point in the centered tail
cube is recovered exactly for all sufficiently late terms.
-/

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ}

private def compress (q : ℝ) (x : E^(n+2)) : E^(n+2) :=
  consE (q * x 0) (consE (q * x (Fin.succ 0)) (tails x))

private theorem measurable_compress (q : ℝ) : Measurable (compress (n := n) q) :=
  measurable_consE.comp ((measurable_const.mul (PiLp.continuous_apply 2 _ 0).measurable).prodMk
    (measurable_consE.comp ((measurable_const.mul
      (PiLp.continuous_apply 2 _ (Fin.succ 0)).measurable).prodMk measurable_tails)))

private theorem measurable_proj : Measurable (tProj (d := n)) := by
  refine Measurable.of_eval fun i => ?_
  exact (AddCircle.continuous_mk' (1:ℝ)).measurable.comp (PiLp.continuous_apply 2 _ i).measurable

private theorem compress_inv (q : ℝ) (hq : q ≠ 0) (x : E^(n+2)) :
    compress q⁻¹ (compress q x) = x := by
  refine ext_consE ?_ (ext_consE ?_ ?_)
  · simp [compress,hq]
  · change q⁻¹ * (q * x (Fin.succ 0)) = _
    rw [inv_mul_cancel_left₀ hq]
    rfl
  · rfl

private theorem eventually_cube {x : E^(n+2)} (hx : tails x ∈ cCube n) :
    ∀ᶠ j : ℕ in atTop, compress (1/(j+1 : ℝ)) x ∈ cCube (n+2) := by
  have he (r : ℝ) : ∀ᶠ j : ℕ in atTop, 1/(j+1 : ℝ) * r ∈ Ioc (-1/2 : ℝ) (1/2) := by
    have ht : Tendsto (fun j : ℕ => 1/(j+1 : ℝ) * r) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const r
    exact ht.eventually (Ioc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [he (x 0),he (x (Fin.succ 0))] with j h₁ h₂ i
  exact Fin.cases h₁ (fun l => Fin.cases h₂ (fun k => hx k) l) i

private theorem e_int_proj {d : ℕ} (a : Fin d → ℤ) (x : E^d) :
    mFourier a (tProj x) = e (intVec a) x := by
  simp only [mFourier, ContinuousMap.coe_mk, tProj, fourier_coe_apply, e, PiLp.inner_apply,
    ← Complex.exp_sum, intVec]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

private theorem compress_fourier (q : ℝ) (a : Fin (n+2) → ℤ) (x : E^(n+2)) :
    mFourier a (tProj (compress q x)) = e (pack (q • intVec ![a 0,a (Fin.succ 0)])
      (Fin.tail (Fin.tail a))) x := by
  have ha : intVec a = consE (a 0) (consE (a (Fin.succ 0))
      (intVec (Fin.tail (Fin.tail a)))) := by
    refine ext_consE rfl (ext_consE rfl ?_)
    rfl
  have he : x = consE (x 0) (consE (x (Fin.succ 0)) (tails x)) :=
    ((congrArg (consE (x 0)) (consE_tailE (tailE x))).trans (consE_tailE x)).symm
  rw [e_int_proj,ha,e_eq_exp_ofReal_mul_I,e_eq_exp_ofReal_mul_I]
  conv_rhs => rw [he]
  simp only [compress,pack,inner_consE,PiLp.smul_apply,smul_eq_mul]
  change Complex.exp (((2 * Real.pi * ((a 0 : ℝ) * (q * x 0) +
      ((a (Fin.succ 0) : ℝ) * (q * x (Fin.succ 0)) + _)) : ℝ) : ℂ) * Complex.I) = _
  congr 4
  simp [intVec]
  ring

/-- Character tests determine a finite measure with centered tail coordinates. -/
theorem mixed_unique {μ ν : Measure (E^(n+2))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ z ∂μ, tails z ∈ cCube n) (hν : ∀ᵐ z ∂ν, tails z ∈ cCube n)
    (h : ∀ (v : E^2) (m : Fin n → ℤ),
      ∫ z, e (pack v m) z ∂μ = ∫ z, e (pack v m) z ∂ν) : μ = ν := by
  let f (q : ℝ) : (E^(n+2)) → T^(n+2) := tProj ∘ compress q
  let g (q : ℝ) : (T^(n+2)) → E^(n+2) := compress q⁻¹ ∘ tLift (n+2)
  have hf (q : ℝ) : Measurable (f q) := measurable_proj.comp (measurable_compress q)
  have hg (q : ℝ) : Measurable (g q) :=
    (measurable_compress _).comp measurableEmbedding_tLift.measurable
  have he (q : ℝ) : μ.map (f q) = ν.map (f q) := by
    refine measure_eq_of_fourier_eq fun a => ?_
    rw [integral_map (hf q).aemeasurable (mFourier a).continuous.aestronglyMeasurable,
      integral_map (hf q).aemeasurable (mFourier a).continuous.aestronglyMeasurable]
    simp only [f, Function.comp_apply, compress_fourier]
    exact h _ _
  ext B hB
  let q (j : ℕ) := 1/(j+1 : ℝ)
  let A (j : ℕ) := f (q j) ⁻¹' (g (q j) ⁻¹' B)
  have hA (j : ℕ) : MeasurableSet (A j) := hf _ (hg _ hB)
  have hlim (ρ : Measure (E^(n+2))) [IsFiniteMeasure ρ]
      (hρ : ∀ᵐ z ∂ρ, tails z ∈ cCube n) :
      Tendsto (fun j => ρ (A j)) atTop (𝓝 (ρ B)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hB hA ?_
    filter_upwards [hρ] with z hz
    filter_upwards [eventually_cube hz] with j hj
    have hq : q j ≠ 0 := by unfold q; positivity
    change compress (q j)⁻¹ (tLift (n+2) (tProj (compress (q j) z))) ∈ B ↔ _
    rw [tLift_tProj hj,compress_inv _ hq]
  have hsame (j : ℕ) : μ (A j) = ν (A j) := by
    unfold A
    rw [← Measure.map_apply (hf _) (hg _ hB),he,Measure.map_apply (hf _) (hg _ hB)]
  exact tendsto_nhds_unique ((hlim μ hμ).congr hsame) (hlim ν hν)

end RieszBases.Suspension
