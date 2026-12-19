module

public import RieszBases.Necessity.TwistedTest

@[expose] public section

/-!
# Spectral measures of elementary vectors for the twisted representation

* `boxMeasure ρ = ρ ⊠ |·|`: the image of `ρ ⊗ |·|_{𝕋^n}` under `(η, ξ) ↦ (η, ξ) ∈ 𝕋^{n+1}`; its
  Fourier coefficients are `1_{k'' = 0} ∫ χ_{k₀} dρ` (`integral_mFourier_boxMeasure`) and its value
  on a Borel set is the `ρ`-integral of the Haar measures of the slices (`boxMeasure_apply`);
* `spMeasure_single`: the spectral measure of `δ_m ⊗ f` for `L` is `ρ ⊠ |·|` whenever the Fourier
  coefficients of `ρ` are `⟪f, U_{(j,0)} f⟫`;
* `spec_eq_zero_of_null_slices` (negligible sets): Borel sets all of whose `ξ`-slices are Haar-null
  have spectral projection zero;
* `spMeasure_oneH`, `spMeasure_eigen`: the spectral measures of `𝟙` and of `δ₀ ⊗ g` for an
  eigenfunction `g` of `U_{e₀}`;
* multiplication operators: `twMul_single`, `adjoint_twMul`, and the consequences of the
  eigenfunction patching, `twMul_twMul_conj` and `twMul_conj_mem_invSet`.
-/

open MeasureTheory Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

namespace RieszBases

noncomputable local instance instMeasureSpaceUnitAddCircleEl : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsProbabilityMeasureUnitAddCircleEl :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ}

/-! ### The measures `ρ ⊠ |·|` -/

/-- `(η, ξ) ↦ (η, ξ) ∈ 𝕋^{n+1}`. -/
def consT (p : UnitAddCircle × UnitAddTorus (Fin n)) : UnitAddTorus (Fin (n + 1)) :=
  Fin.cons p.1 p.2

theorem measurable_consT : Measurable (consT (n := n)) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

/-- `ρ ⊠ |·|`. -/
noncomputable def boxMeasure (ρ : Measure UnitAddCircle) : Measure (UnitAddTorus (Fin (n + 1))) :=
  (ρ.prod (volume : Measure (UnitAddTorus (Fin n)))).map consT

instance (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (boxMeasure (n := n) ρ) := by
  unfold boxMeasure; infer_instance

theorem mFourier_consT (k : Fin (n + 1) → ℤ) (p : UnitAddCircle × UnitAddTorus (Fin n)) :
    mFourier k (consT p) = fourier (k 0) p.1 * mFourier (Fin.tail k) p.2 := by
  simp only [mFourier, ContinuousMap.coe_mk, consT, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  rfl

theorem mFourier_cons_zero (j : ℤ) (θ : UnitAddTorus (Fin (n + 1))) :
    mFourier (Fin.cons j 0 : Fin (n + 1) → ℤ) θ = fourier j (θ 0) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, fourier_zero, Finset.prod_const_one, mul_one]

theorem integral_mFourier_boxMeasure (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ]
    (k : Fin (n + 1) → ℤ) :
    ∫ θ, mFourier k θ ∂(boxMeasure ρ) =
      (∫ η, fourier (k 0) η ∂ρ) * (if Fin.tail k = 0 then 1 else 0) := by
  rw [boxMeasure, integral_map measurable_consT.aemeasurable
    (mFourier k).continuous.aestronglyMeasurable]
  simp_rw [mFourier_consT]
  rw [integral_prod_mul (fun η => fourier (k 0) η) (fun ξ => mFourier (Fin.tail k) ξ),
    integral_mFourier]

theorem boxMeasure_apply (ρ : Measure UnitAddCircle) [SFinite ρ]
    {B : Set (UnitAddTorus (Fin (n + 1)))} (hB : MeasurableSet B) :
    boxMeasure ρ B =
      ∫⁻ η, volume {ξ : UnitAddTorus (Fin n) | (Fin.cons η ξ : UnitAddTorus (Fin (n + 1))) ∈ B}
        ∂ρ := by
  rw [boxMeasure, Measure.map_apply measurable_consT hB, Measure.prod_apply (measurable_consT hB)]
  rfl

/-! ### Spectral measures of elementary vectors -/

section Rep

variable {c : (Fin (n + 1) → ℤ) → ℂ} {γ : ℝ} (ν : Measure (Hull c γ))
  [IsProbabilityMeasure ν] (hν : ∀ k, MeasurePreserving (hullAct c γ k) ν ν)

theorem spMeasure_single (m : Fin n → ℤ) (f : Lp ℂ 2 ν) (ρ : Measure UnitAddCircle)
    [IsFiniteMeasure ρ]
    (hρ : ∀ j : ℤ, ⟪f, koopOp ν hν (Fin.cons j 0) f⟫_ℂ = ∫ η, fourier j η ∂ρ) :
    (twRep ν hν).spMeasure (lp.single 2 m f) = boxMeasure ρ := by
  refine (twRep ν hν).spMeasure_eq_of_fourier _ fun k => ?_
  rw [integral_mFourier_boxMeasure, twRep_S, twL_single, inner_single_single]
  by_cases hk : Fin.tail k = 0
  · obtain ⟨j, rfl⟩ : ∃ j : ℤ, k = Fin.cons j 0 := ⟨k 0, by rw [← hk, Fin.cons_self_tail]⟩
    simp [hρ]
  · have hm : m ≠ m + Fin.tail k := fun h => hk (by simpa using h)
    simp [hm, hk]

/-- The image of the spectral measure of `f` for `U` under `θ ↦ θ₀`. -/
noncomputable def rhoF (f : Lp ℂ 2 ν) : Measure UnitAddCircle :=
  ((koopman ν hν).spMeasure f).map (fun θ => θ 0)

instance (f : Lp ℂ 2 ν) : IsFiniteMeasure (rhoF ν hν f) := by
  unfold rhoF; infer_instance

theorem rhoF_fourier (f : Lp ℂ 2 ν) (j : ℤ) :
    ⟪f, koopOp ν hν (Fin.cons j 0) f⟫_ℂ = ∫ η, fourier j η ∂(rhoF ν hν f) := by
  rw [rhoF, integral_map (measurable_pi_apply 0).aemeasurable
    (fourier (T := (1 : ℝ)) j).continuous.aestronglyMeasurable, ← koopman_S,
    (koopman ν hν).inner_S_self]
  simp_rw [mFourier_cons_zero]

/-- **Negligible sets** (`lem:elementary` (4)). -/
theorem spec_eq_zero_of_null_slices {B : Set (UnitAddTorus (Fin (n + 1)))} (hB : MeasurableSet B)
    (hnull : ∀ η : UnitAddCircle,
      volume {ξ : UnitAddTorus (Fin n) | (Fin.cons η ξ : UnitAddTorus (Fin (n + 1))) ∈ B} = 0) :
    (twRep ν hν).spec B = 0 := by
  have hsingle : ∀ (m : Fin n → ℤ) (f : Lp ℂ 2 ν),
      (twRep ν hν).spec B (lp.single 2 m f) = 0 := by
    intro m f
    have h1 := (twRep ν hν).norm_spec_sq hB (lp.single 2 m f)
    rw [spMeasure_single ν hν m f (rhoF ν hν f) (rhoF_fourier ν hν f), measureReal_def,
      boxMeasure_apply _ hB] at h1
    simp only [hnull, lintegral_zero, ENNReal.toReal_zero] at h1
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
  refine ContinuousLinearMap.ext fun x => ?_
  have hs := (lp.hasSum_single (p := 2) (by norm_num) x).map ((twRep ν hν).spec B)
    ((twRep ν hν).spec B).continuous
  have h0 : ((twRep ν hν).spec B) ∘ (fun i => lp.single 2 i (x i)) = fun _ => 0 :=
    funext fun i => hsingle i (x i)
  rw [h0] at hs
  rw [zero_apply]
  exact hs.unique hasSum_zero

theorem inner_oneLp_self : ⟪oneLp ν, oneLp ν⟫_ℂ = 1 := by
  have h0 : (oneLp ν : Hull c γ → ℂ) =ᵐ[ν] fun _ => (1 : ℂ) := (memLp_const (1 : ℂ)).coeFn_toLp
  have h1 : (fun y => ⟪(oneLp ν) y, (oneLp ν) y⟫_ℂ) =ᵐ[ν] fun _ => (1 : ℂ) := by
    filter_upwards [h0] with y hy
    rw [hy]
    simp
  rw [L2.inner_def, integral_congr_ae h1]
  simp

theorem norm_oneLp : ‖oneLp ν‖ = 1 := by
  have h : ‖oneLp ν‖ ^ 2 = RCLike.re ⟪oneLp ν, oneLp ν⟫_ℂ := norm_sq_eq_re_inner (oneLp ν)
  rw [inner_oneLp_self, RCLike.one_re] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [h, one_pow])

theorem spMeasure_oneH : (twRep ν hν).spMeasure (oneH ν) = boxMeasure (Measure.dirac 0) := by
  refine spMeasure_single ν hν 0 (oneLp ν) _ fun j => ?_
  rw [← koopman_S, koopman_oneLp, inner_oneLp_self, MeasureTheory.integral_dirac,
    fourier_eval_zero]

theorem koopOp_cons_eigen {g : Lp ℂ 2 ν} {ω : UnitAddCircle}
    (hg : koopOp ν hν e0Z g = fourier 1 ω • g) (j : ℤ) :
    koopOp ν hν (Fin.cons j 0) g = fourier j ω • g := by
  have hcons : ∀ a b : ℤ,
      (Fin.cons (a + b) 0 : Fin (n + 1) → ℤ) = Fin.cons a 0 + Fin.cons b 0 := by
    intro a b; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have hneg : koopOp ν hν (Fin.cons (-1) 0) g = fourier (-1) ω • g := by
    have h1 : koopOp ν hν (Fin.cons (-1) 0) (koopOp ν hν e0Z g) = g := by
      rw [koopOp_koopOp, show (Fin.cons (-1) 0 : Fin (n + 1) → ℤ) + e0Z = 0 from ?_, koopOp_zero]
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [e0Z]
    rw [hg, map_smul] at h1
    calc koopOp ν hν (Fin.cons (-1) 0) g
        = (fourier (-1) ω * fourier 1 ω) • koopOp ν hν (Fin.cons (-1) 0) g := by
          rw [← fourier_add, neg_add_cancel, fourier_zero, one_smul]
      _ = fourier (-1) ω • g := by rw [mul_smul, h1]
  refine Int.induction_on j ?_ ?_ ?_
  · rw [show (Fin.cons (0 : ℤ) 0 : Fin (n + 1) → ℤ) = 0 by
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> rfl, koopOp_zero, fourier_zero, one_smul]
  · intro i ih
    rw [hcons, ← koopOp_koopOp, show (Fin.cons (1 : ℤ) 0 : Fin (n + 1) → ℤ) = e0Z from rfl, hg,
      map_smul, ih, smul_smul]
    congr 1
    rw [fourier_add, mul_comm]
  · intro i ih
    rw [sub_eq_add_neg, hcons, ← koopOp_koopOp, hneg, map_smul, ih, smul_smul]
    congr 1
    rw [fourier_add, mul_comm]

theorem spMeasure_eigen {g : Lp ℂ 2 ν} {ω : UnitAddCircle}
    (hg : koopOp ν hν e0Z g = fourier 1 ω • g) :
    (twRep ν hν).spMeasure (lp.single 2 0 g) = boxMeasure ((‖g‖₊ ^ 2) • Measure.dirac ω) := by
  refine spMeasure_single ν hν 0 g _ fun j => ?_
  rw [koopOp_cons_eigen ν hν hg j, inner_smul_right, inner_self_eq_norm_sq_to_K,
    integral_smul_nnreal_measure, MeasureTheory.integral_dirac]
  rw [NNReal.smul_def, Complex.real_smul]
  push_cast
  exact mul_comm _ _

/-! ### Multiplication operators -/

omit [IsProbabilityMeasure ν] in
theorem twMul_single (ψ : Hull c γ → ℂ) (hψ : Measurable ψ) (hψ1 : ∀ y, ‖ψ y‖ ≤ 1)
    (m : Fin n → ℤ) (v : Lp ℂ 2 ν) :
    twMul ν ψ hψ hψ1 (lp.single 2 m v) = lp.single 2 m (mulL2 ν ψ hψ 1 hψ1 v) := by
  rw [twMul, lpTwist_single]
  rfl

theorem twMul_oneH (ψ : Hull c γ → ℂ) (hψ : Measurable ψ) (hψ1 : ∀ y, ‖ψ y‖ ≤ 1) :
    twMul ν ψ hψ hψ1 (oneH ν) = lp.single 2 0 (fnL2 ν ψ hψ hψ1) := by
  rw [oneH, twMul_single]
  rfl

theorem measurable_star_comp {ψ : Hull c γ → ℂ} (hψ : Measurable ψ) : Measurable (star ∘ ψ) :=
  continuous_star.measurable.comp hψ

theorem norm_star_comp_le {ψ : Hull c γ → ℂ} (hψ1 : ∀ y, ‖ψ y‖ ≤ 1) (y : Hull c γ) :
    ‖(star ∘ ψ) y‖ ≤ 1 := by
  rw [Function.comp_apply, norm_star]; exact hψ1 y

omit [IsProbabilityMeasure ν] in
theorem inner_mulL2_star_left {ψ : Hull c γ → ℂ} (hψ : Measurable ψ) (hψ1 : ∀ y, ‖ψ y‖ ≤ 1)
    (F G : Lp ℂ 2 ν) :
    ⟪mulL2 ν (star ∘ ψ) (measurable_star_comp hψ) 1 (norm_star_comp_le hψ1) F, G⟫_ℂ =
      ⟪F, mulL2 ν ψ hψ 1 hψ1 G⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2 ν (star ∘ ψ) (measurable_star_comp hψ) 1 (norm_star_comp_le hψ1) F,
    coeFn_mulL2 ν ψ hψ 1 hψ1 G] with y h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, Function.comp_apply, map_mul, Complex.star_def,
    Complex.conj_conj]
  ring

omit [IsProbabilityMeasure ν] in
theorem adjoint_twMul (ψ : Hull c γ → ℂ) (hψ : Measurable ψ) (hψ1 : ∀ y, ‖ψ y‖ ≤ 1) :
    ContinuousLinearMap.adjoint (twMul ν ψ hψ hψ1) =
      twMul ν (star ∘ ψ) (measurable_star_comp hψ) (norm_star_comp_le hψ1) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext m
  rw [twMul_apply, twMul_apply, inner_mulL2_star_left]

theorem eigen_entry {lam : ℂ} {x : TwH ν} (hx : twL ν hν e0Z x = lam • x) (m : Fin n → ℤ) :
    koopOp ν hν e0Z (x m) = lam • x m := by
  have := congrArg (fun z : TwH ν => z m) hx
  simpa [twL_apply, tail_e0Z] using this

/-- `g · (ḡ · x) = x` for eigenvectors `x` of `L_{e₀}`, by the support property of `g`. -/
theorem twMul_twMul_conj {g : Hull c γ → ℂ} (hg : Measurable g) (hg1 : ∀ y, ‖g y‖ ≤ 1)
    (hg01 : ∀ y, g y = 0 ∨ ‖g y‖ = 1) {lam : ℂ}
    (hsupp : ∀ f : Lp ℂ 2 ν, koopOp ν hν e0Z f = lam • f → ∀ᵐ y ∂ν, g y = 0 → f y = 0)
    {x : TwH ν} (hx : twL ν hν e0Z x = lam • x) :
    twMul ν g hg hg1 (twMul ν (star ∘ g) (measurable_star_comp hg) (norm_star_comp_le hg1) x) =
      x := by
  refine lp.ext (funext fun m => ?_)
  show mulL2 ν g hg 1 hg1
    (mulL2 ν (star ∘ g) (measurable_star_comp hg) 1 (norm_star_comp_le hg1) (x m)) = x m
  refine Lp.ext ?_
  have hs := hsupp (x m) (eigen_entry ν hν hx m)
  filter_upwards [coeFn_mulL2 ν g hg 1 hg1
      (mulL2 ν (star ∘ g) (measurable_star_comp hg) 1 (norm_star_comp_le hg1) (x m)),
    coeFn_mulL2 ν (star ∘ g) (measurable_star_comp hg) 1 (norm_star_comp_le hg1) (x m), hs]
    with y h1 h2 h3
  rw [h1, h2]
  rcases hg01 y with h | h
  · rw [h3 h]
    simp
  · have e : g y * (star ∘ g) y = 1 := by
      rw [Function.comp_apply, Complex.star_def, Complex.mul_conj', h]
      simp
    rw [← mul_assoc, e, one_mul]

/-- `ḡ · x` is `L_{e₀}`-invariant for eigenvectors `x` of `L_{e₀}` with eigenvalue `λ`. -/
theorem twMul_conj_mem_invSet {g : Hull c γ → ℂ} (hg : Measurable g) (hg1 : ∀ y, ‖g y‖ ≤ 1)
    {lam : ℂ} (hlam : ‖lam‖ = 1) (hge : ∀ᵐ y ∂ν, g (hullAct c γ e0Z y) = lam * g y)
    {x : TwH ν} (hx : twL ν hν e0Z x = lam • x) :
    twMul ν (star ∘ g) (measurable_star_comp hg) (norm_star_comp_le hg1) x ∈ invSet ν hν := by
  rw [mem_invSet_iff]
  intro m
  rw [twMul_apply, koopOp_mulL2, eigen_entry ν hν hx m]
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2 ν ((star ∘ g) ∘ hullAct c γ e0Z)
      ((measurable_star_comp hg).comp (measurable_hullAct e0Z)) 1
      (fun _ => norm_star_comp_le hg1 _) (lam • x m),
    coeFn_mulL2 ν (star ∘ g) (measurable_star_comp hg) 1 (norm_star_comp_le hg1) (x m),
    Lp.coeFn_smul lam (x m), hge] with y h1 h2 h3 h4
  rw [h1, h2, h3]
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, h4, Complex.star_def, map_mul]
  have e : (starRingEnd ℂ) lam * lam = 1 := by
    rw [Complex.conj_mul', hlam]; simp
  linear_combination ((starRingEnd ℂ) (g y) * (x m) y) * e

theorem koopOp_fnL2_eigen {g : Hull c γ → ℂ} (hg : Measurable g) (hg1 : ∀ y, ‖g y‖ ≤ 1)
    {lam : ℂ} (hge : ∀ᵐ y ∂ν, g (hullAct c γ e0Z y) = lam * g y) :
    koopOp ν hν e0Z (fnL2 ν g hg hg1) = lam • fnL2 ν g hg hg1 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_koopOp ν hν e0Z (fnL2 ν g hg hg1),
    (hν e0Z).quasiMeasurePreserving.ae_eq_comp (coeFn_fnL2 ν g hg hg1),
    Lp.coeFn_smul lam (fnL2 ν g hg hg1), coeFn_fnL2 ν g hg hg1, hge] with y h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [h5, h4]

theorem norm_fnL2_le {g : Hull c γ → ℂ} (hg : Measurable g) (hg1 : ∀ y, ‖g y‖ ≤ 1) :
    ‖fnL2 ν g hg hg1‖ ≤ 1 :=
  (norm_mulL2_le ν hg hg1 (oneLp ν)).trans (norm_oneLp ν).le

end Rep

end RieszBases
