module

public import RieszBases.Necessity.Suspension.Cuts
public import RieszBases.Necessity.Suspension.Tail

@[expose] public section

/-!
# Scalar measures for the joint spectral model

Summing the component densities gives a finite measure supported on the
centered tail cube. Its integral formula will give both commutation and
strong convergence results.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (D : Data n)

def density (x : D.W) : Measure (E^(n+2)) :=
  Measure.sum fun i : Block => (densMeasure (D.fourier x i)).map (freq i.2)

theorem density_univ (x : D.W) : D.density x univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [density, Measure.sum_apply _ .univ]
  simp_rw [Measure.map_apply (measurable_freq _) .univ,preimage_univ,densMeasure_univ]
  have h : HasSum (fun i => ‖D.fourier x i‖ ^ 2) (‖x‖ ^ 2) := by
    simpa [Real.rpow_two] using lp.hasSum_norm (p := 2) (by norm_num) (D.fourier x)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable, h.tsum_eq]

instance (x : D.W) : IsFiniteMeasure (D.density x) :=
  ⟨by rw [D.density_univ]; exact ENNReal.ofReal_lt_top⟩

theorem density_tail (x : D.W) :
    ∀ᵐ z ∂D.density x, tails z ∈ cCube n := by
  rw [density,Measure.ae_sum_iff]
  intro i
  exact ae_map_iff (measurable_freq i.2).aemeasurable
    (measurable_tails measurableSet_cCube) |>.mpr
      (ae_of_all _ fun θ => by
        rw [tails,freq_tail]
        exact tLift_mem_cCube (Fin.tail (Fin.tail θ)))

private theorem integral_of_coeffs {J X Z H : Type*} [Countable J]
    [MeasurableSpace X] [MeasurableSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : J → Measure X) (V : H ≃ₗᵢ[ℂ] lp (fun i => Lp ℂ 2 (μ i)) 2)
    (b : J → X → Z) (h : ∀ i, Measurable (b i)) (x y : H)
    (hfin : IsFiniteMeasure (Measure.sum fun i => (densMeasure (V x i)).map (b i)))
    {f : Z → ℂ} (hm : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1)
    (ha : ∀ i, V y i =ᵐ[μ i] fun θ => f (b i θ) * V x i θ) :
    ⟪x,y⟫_ℂ = ∫ z, f z ∂(Measure.sum fun i => (densMeasure (V x i)).map (b i)) := by
  have hi : Integrable f (Measure.sum fun i => (densMeasure (V x i)).map (b i)) :=
    (integrable_const 1).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  rw [integral_sum_measure hi, ← V.inner_map_map x y,lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  have he : V y i = mulL2 (μ i) (f ∘ b i)
      (hm.comp (h i)) 1 (fun _ => hb _) (V x i) :=
    Lp.ext ((ha i).trans (coeFn_mulL2 _ _ _ _ _ _).symm)
  rw [he,inner_mulL2_self,integral_map (h i).aemeasurable hm.aestronglyMeasurable]
  rfl

theorem integral_density (x y : D.W) {f : (E^(n+2)) → ℂ} (hm : Measurable f)
    (hb : ∀ z, ‖f z‖ ≤ 1) (ha : ∀ i : Block, D.fourier y i =ᵐ[D.R.modelMeasure i.1]
      fun θ => f (freq i.2 θ) * D.fourier x i θ) :
    ⟪x,y⟫_ℂ = ∫ z, f z ∂D.density x :=
  integral_of_coeffs (fun i : Block => D.R.modelMeasure i.1) D.fourier (fun i => freq i.2)
    (fun _ => measurable_freq _) x y (inferInstanceAs (IsFiniteMeasure (D.density x))) hm hb ha

theorem inner_cut_eq (x : D.W) {B : Set (E^(n+2))} (hB : MeasurableSet B) :
    ⟪x,D.cut B x⟫_ℂ = ∫ z, B.indicator (1 : (E^(n+2)) → ℂ) z ∂D.density x := by
  refine D.integral_density x _ (measurable_one.indicator hB) (norm_indicator_one_le B) fun i => ?_
  refine (D.fourier_cut hB x i).trans (ae_of_all _ fun θ => ?_)
  by_cases h : freq i.2 θ ∈ B <;> simp [h]

theorem norm_cut_sq (x : D.W) {B : Set (E^(n+2))} (hB : MeasurableSet B) :
    ‖D.cut B x‖ ^ 2 = (D.density x).real B := by
  have he := D.inner_cut_eq x hB
  rw [integral_indicator hB] at he
  simp only [Pi.one_apply,setIntegral_const,Complex.real_smul,mul_one] at he
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), Kato.inner_apply_left (D.isStarProjection_cut hB),
    Kato.apply_apply (D.isStarProjection_cut hB),he]
  simp

theorem inner_twist_eq (x : D.W) (v : E^2) (m : Tail n) :
    ⟪x,D.twist v m x⟫_ℂ = ∫ z, e (pack v m) z ∂D.density x :=
  D.integral_density _ _ (measurable_e _) (fun _ => (norm_e _ _).le) (D.fourier_twist _ _ x)

set_option maxHeartbeats 600000 in
theorem inner_scalar_flow_eq (x : D.W) (w : E^(n+2)) (s : ℝ) :
    ⟪x,(D.scalar w).flow s x⟫_ℂ = ∫ z, e (s • w) z ∂D.density x := by
  refine D.integral_density x _ (measurable_e (s • w)) (fun _ => (norm_e _ _).le) fun i => ?_
  have he : D.U.symm ((D.scalar w).flow s x) = flow D.R (s • w) (D.U.symm x) :=
    (congrArg (fun T : D.W →L[ℂ] D.W => D.U.symm (T x)) (D.scalar_flow w s)).trans
      (D.U.symm_apply_apply _)
  exact (congrArg (fun z : D.G => (model D.R z i : UnitAddTorus (Fin (n+2)) → ℂ)) he).eventuallyEq.trans
    (model_flow D.R _ _ i)

end RieszBases.Suspension.Data
