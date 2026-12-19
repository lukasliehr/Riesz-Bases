module

public import RieszBases.Necessity.Hull
public import RieszBases.Spectral.Calculus

@[expose] public section

/-!
# The fiber estimate (Proposition 7.1 for the group `ℤ^d`)

Let `R` be a unitary representation of `ℤ^d` on a separable Hilbert space, `K` a Borel subset of
the torus with Fourier coefficients `c k = ∫_K mFourier k`, and `M` an orthogonal projection.
If the "test-vector inequality"
`|∑_{m,n} conj(φ m) φ n c(n-m) ⟪f, S_{m-n} f⟫ - ‖φ‖² ⟪f, M f⟫| ≤ γ ‖φ‖² ‖f‖²`
holds for all finitely supported `φ` and all `f`, then for almost every `s` in the torus,
`‖𝟙_{K - s}(𝐃) - M‖ ≤ γ` (`ae_norm_spec_sub_le`). The left-hand side is an integral over the
torus of `|φ̂(s)|²` against `⟪f, 𝟙_{K-s}(𝐃) f⟫ - ⟪f, M f⟫` (`toep_eq_integral`), and an `L^∞`
bound follows from bounds against all `|φ̂|²` (`ae_abs_le_of_forall_trigPoly`).
-/

open MeasureTheory Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

namespace RieszBases

noncomputable local instance instMeasureSpaceUnitAddCircleFiber : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircleFiber :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasureUnitAddCircleFiber :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

/-! ### Trigonometric polynomials -/

/-- The trigonometric polynomial `∑_{n ∈ S} φ n e_n`. -/
noncomputable def trigPoly (S : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ)
    (s : UnitAddTorus (Fin d)) : ℂ :=
  ∑ n ∈ S, φ n * mFourier n s

theorem continuous_trigPoly (S : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) :
    Continuous (trigPoly S φ) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (mFourier n).continuous

theorem mFourier_neg_apply (n : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    mFourier n (-x) = mFourier (-n) x := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, smul_neg, neg_smul]

theorem mFourier_add_apply (n : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem conj_mFourier_mul (m n : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    conj (mFourier m x) * mFourier n x = mFourier (n - m) x := by
  rw [← mFourier_neg, ← mFourier_add, sub_eq_neg_add]

theorem normSq_trigPoly (S : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    ((‖trigPoly S φ x‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, conj (φ m) * φ n * mFourier (n - m) x := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul', trigPoly, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, ← conj_mFourier_mul]
  ring

theorem integrable_continuous_torus' {g : UnitAddTorus (Fin d) → ℂ} (hg : Continuous g)
    (μ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ] : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- The Fourier coefficients `c k = ∫_K mFourier k`. -/
noncomputable def fourierCoeffSet (K : Set (UnitAddTorus (Fin d))) (k : Fin d → ℤ) : ℂ :=
  ∫ t in K, mFourier k t

/-- Convolving `|φ̂|²` with `𝟙_K`. -/
theorem integral_normSq_trigPoly_mul_indicator {K : Set (UnitAddTorus (Fin d))}
    (hK : MeasurableSet K) (S : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ)
    (θ : UnitAddTorus (Fin d)) :
    ∫ s, ((‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) * K.indicator 1 (s + θ) =
      ∑ m ∈ S, ∑ n ∈ S, conj (φ m) * φ n * fourierCoeffSet K (n - m) * mFourier (m - n) θ := by
  set G : UnitAddTorus (Fin d) → ℂ := fun t =>
    ((‖trigPoly S φ (t - θ)‖ ^ 2 : ℝ) : ℂ) * K.indicator 1 t with hG
  have h1 : ∫ s, ((‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) * K.indicator 1 (s + θ) = ∫ t, G t := by
    rw [← integral_add_right_eq_self G θ]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [hG, add_sub_cancel_right]
  have h2 : ∫ t, G t = ∫ t in K, ((‖trigPoly S φ (t - θ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_indicator hK]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hG]
    by_cases ht : t ∈ K
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht]
  have h3 : ∀ t, ((‖trigPoly S φ (t - θ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, conj (φ m) * φ n * mFourier (m - n) θ * mFourier (n - m) t := by
    intro t
    rw [normSq_trigPoly]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [sub_eq_add_neg t θ, mFourier_add_apply, mFourier_neg_apply, neg_sub]
    ring
  rw [h1, h2]
  simp_rw [h3]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ =>
    (integrable_continuous_torus' (mFourier (n - m)).continuous _).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun n _ =>
    (integrable_continuous_torus' (mFourier (n - m)).continuous _).const_mul _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, fourierCoeffSet]
  ring

theorem integral_normSq_trigPoly (S : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) :
    ∫ s, ‖trigPoly S φ s‖ ^ 2 = ∑ n ∈ S, ‖φ n‖ ^ 2 := by
  have h : ∫ s, ((‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) = ((∑ n ∈ S, ‖φ n‖ ^ 2 : ℝ) : ℂ) := by
    classical
    simp_rw [normSq_trigPoly]
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ =>
      (integrable_continuous_torus' (mFourier (n - m)).continuous _).const_mul _]
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum _ fun n _ =>
      (integrable_continuous_torus' (mFourier (n - m)).continuous _).const_mul _]
    simp_rw [integral_const_mul, integral_mFourier, sub_eq_zero]
    rw [Finset.sum_eq_single m (fun n _ hn => by rw [ite_eq_right hn, mul_zero])
      (fun h => absurd hm h), ite_eq_left rfl, mul_one, Complex.conj_mul']
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- The `L²` function of a trigonometric polynomial. -/
theorem coeFn_sum_mFourierLp (S : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) :
    (∑ n ∈ S, φ n • mFourierLp 2 n : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) =ᵐ[volume]
      trigPoly S φ := by
  have h1 := Lp.coeFn_fun_finsetSum S (fun n => φ n • (mFourierLp 2 n :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))))
  have h2 : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      ∀ n ∈ S, (φ n • (mFourierLp 2 n : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))) x =
        φ n * mFourier n x := by
    rw [Finset.eventually_all]
    intro n _
    filter_upwards [Lp.coeFn_smul (φ n) (mFourierLp 2 n :
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))), coeFn_mFourierLp 2 n] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, trigPoly]
  exact Finset.sum_congr rfl hx2

theorem ae_notMem_of_setIntegral_nonpos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Set α} (hE : MeasurableSet E) {F : α → ℝ} (hF : IntegrableOn F E μ)
    (hpos : ∀ s ∈ E, 0 < F s) (hle : ∫ s in E, F s ∂μ ≤ 0) : ∀ᵐ s ∂μ, s ∉ E := by
  have h0 : 0 ≤ᵐ[μ.restrict E] F := (ae_restrict_iff' hE).2 (ae_of_all _ fun s hs => (hpos s hs).le)
  have heq : ∫ s in E, F s ∂μ = 0 := le_antisymm hle (integral_nonneg_of_ae h0)
  have hz := (integral_eq_zero_iff_of_nonneg_ae h0 hF).1 heq
  have := (ae_restrict_iff' hE).1 hz
  filter_upwards [this] with s hs hsE
  exact (hpos s hsE).ne' (hs hsE)

/-- **`L^∞` bounds from trigonometric polynomials.** If `|∫ |φ̂|² g| ≤ C ∫ |φ̂|²` for all
trigonometric polynomials `φ̂`, then `|g| ≤ C` almost everywhere. -/
theorem ae_abs_le_of_forall_trigPoly {g : UnitAddTorus (Fin d) → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ s, |g s| ≤ B) {C : ℝ}
    (h : ∀ (S : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ),
      |∫ s, ‖trigPoly S φ s‖ ^ 2 * g s| ≤ C * ∫ s, ‖trigPoly S φ s‖ ^ 2) :
    ∀ᵐ s, |g s| ≤ C := by
  set μ : Measure (UnitAddTorus (Fin d)) := volume with hμ
  have hgc : Measurable fun s => (g s : ℂ) := Complex.measurable_ofReal.comp hg
  have hgB : ∀ s, ‖(g s : ℂ)‖ ≤ B := fun s => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB s
  set T := mulL2 μ (fun s => (g s : ℂ)) hgc B hgB with hT
  have hform : ∀ F : Lp ℂ 2 μ, (⟪F, T F⟫_ℂ).re = ∫ s, ‖F s‖ ^ 2 * g s ∂μ := by
    intro F
    rw [hT, inner_mulL2_self, integral_densMeasure]
    have : ∀ s, ((‖F s‖ ^ 2 : ℝ) : ℂ) * (g s : ℂ) = ((‖F s‖ ^ 2 * g s : ℝ) : ℂ) := by
      intro s; push_cast; ring
    simp_rw [this]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have hnormsq : ∀ F : Lp ℂ 2 μ, ‖F‖ ^ 2 = ∫ s, ‖F s‖ ^ 2 ∂μ := L2_norm_sq_eq_integral
  -- the inequality holds on the whole space
  set Z : Set (Lp ℂ 2 μ) := {F | |(⟪F, T F⟫_ℂ).re| ≤ C * ‖F‖ ^ 2} with hZ
  have hZc : IsClosed Z := by
    refine isClosed_le ?_ (continuous_const.mul (continuous_norm.pow 2))
    exact (Complex.continuous_re.comp (continuous_id.inner T.continuous)).abs
  have hspan : (Submodule.span ℂ (Set.range (mFourierLp 2 : (Fin d → ℤ) → Lp ℂ 2 μ)) :
      Set (Lp ℂ 2 μ)) ⊆ Z := by
    intro F hF
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hF
    have hae := coeFn_sum_mFourierLp c.support c
    have hsum : (c.sum fun i a => a • (mFourierLp 2 i : Lp ℂ 2 μ)) =
        ∑ n ∈ c.support, c n • (mFourierLp 2 n : Lp ℂ 2 μ) := rfl
    simp only [hZ, Set.mem_ofPred_eq]
    rw [hform, hnormsq, hsum]
    have e1 : ∫ s, ‖(∑ n ∈ c.support, c n • (mFourierLp 2 n : Lp ℂ 2 μ)) s‖ ^ 2 * g s ∂μ =
        ∫ s, ‖trigPoly c.support c s‖ ^ 2 * g s :=
      integral_congr_ae (by filter_upwards [hae] with s hs; rw [hs])
    have e2 : ∫ s, ‖(∑ n ∈ c.support, c n • (mFourierLp 2 n : Lp ℂ 2 μ)) s‖ ^ 2 ∂μ =
        ∫ s, ‖trigPoly c.support c s‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hae] with s hs; rw [hs])
    rw [e1, e2]
    exact h c.support c
  have hall : ∀ F : Lp ℂ 2 μ, F ∈ Z := by
    intro F
    have hcl : closure (Submodule.span ℂ (Set.range (mFourierLp 2 : (Fin d → ℤ) → Lp ℂ 2 μ)) :
        Set (Lp ℂ 2 μ)) = Set.univ := by
      rw [← Submodule.topologicalClosure_coe, span_mFourierLp_closure_eq_top (by norm_num)]
      rfl
    have : F ∈ closure (Submodule.span ℂ (Set.range (mFourierLp 2 : (Fin d → ℤ) → Lp ℂ 2 μ)) :
        Set (Lp ℂ 2 μ)) := by rw [hcl]; trivial
    exact closure_minimal hspan hZc this
  -- test against indicators
  have hind : ∀ E : Set (UnitAddTorus (Fin d)), MeasurableSet E →
      |∫ s in E, g s ∂μ| ≤ C * μ.real E := by
    intro E hE
    set F : Lp ℂ 2 μ := indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℂ) with hF
    have hFae := indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top μ E)
      (c := (1 : ℂ))
    have h1 : ∫ s, ‖F s‖ ^ 2 * g s ∂μ = ∫ s in E, g s ∂μ := by
      rw [← integral_indicator hE]
      refine integral_congr_ae ?_
      filter_upwards [hFae] with s hs
      rw [hs]
      by_cases hsE : s ∈ E
      · simp [Set.indicator_of_mem hsE]
      · simp [Set.indicator_of_notMem hsE]
    have h2 : ∫ s, ‖F s‖ ^ 2 ∂μ = μ.real E := by
      rw [← integral_indicator_one hE]
      refine integral_congr_ae ?_
      filter_upwards [hFae] with s hs
      rw [hs]
      by_cases hsE : s ∈ E
      · simp [Set.indicator_of_mem hsE]
      · simp [Set.indicator_of_notMem hsE]
    have := hall F
    simp only [hZ, Set.mem_ofPred_eq] at this
    rwa [hform, hnormsq, h1, h2] at this
  have hgint : ∀ E, IntegrableOn g E μ := fun E =>
    ((integrable_const B).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hB s)).integrableOn
  have hup : ∀ᵐ s ∂μ, s ∉ {s | C < g s} := by
    have hE : MeasurableSet {s | C < g s} := measurableSet_lt measurable_const hg
    refine ae_notMem_of_setIntegral_nonpos hE ((hgint _).sub (integrable_const C).integrableOn)
      (fun s hs => sub_pos.2 hs) ?_
    show ∫ s in {s | C < g s}, (g s - C) ∂μ ≤ 0
    rw [integral_sub (hgint _) (integrable_const C).integrableOn, setIntegral_const, smul_eq_mul]
    have := (le_abs_self _).trans (hind _ hE)
    linarith
  have hlow : ∀ᵐ s ∂μ, s ∉ {s | g s < -C} := by
    have hE : MeasurableSet {s | g s < -C} := measurableSet_lt hg measurable_const
    refine ae_notMem_of_setIntegral_nonpos hE ((integrable_const (-C)).integrableOn.sub (hgint _))
      (fun s hs => sub_pos.2 hs) ?_
    show ∫ s in {s | g s < -C}, (-C - g s) ∂μ ≤ 0
    rw [integral_sub (integrable_const (-C)).integrableOn (hgint _), setIntegral_const, smul_eq_mul]
    have h' := hind _ hE
    have h'' := neg_abs_le (∫ s in {s | g s < -C}, g s ∂μ)
    linarith
  filter_upwards [hup, hlow] with s h1 h2
  simp only [not_lt] at h1 h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-! ### The Toeplitz form as an integral against the spectral measure -/

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (R : UnitaryRepZd d H)

theorem measurableSet_translate {K : Set (UnitAddTorus (Fin d))} (hK : MeasurableSet K)
    (s : UnitAddTorus (Fin d)) : MeasurableSet {θ | s + θ ∈ K} :=
  hK.preimage (measurable_const.add measurable_id)

theorem measurable_spMeasure_translate {K : Set (UnitAddTorus (Fin d))} (hK : MeasurableSet K)
    (f : H) : Measurable fun s => (R.spMeasure f).real {θ | s + θ ∈ K} := by
  have hE : MeasurableSet {p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) | p.1 + p.2 ∈ K} :=
    hK.preimage measurable_add
  exact (measurable_measure_prodMk_left hE).ennreal_toReal

/-- The Toeplitz form of `c = 𝟙̂_K` against the matrix `⟪f, S_{m-n} f⟫` is the integral of `|φ̂|²`
against `s ↦ μ_f(K - s)`. -/
theorem toep_eq_integral {K : Set (UnitAddTorus (Fin d))} (hK : MeasurableSet K)
    (S : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) (f : H) :
    ∑ m ∈ S, ∑ n ∈ S, conj (φ m) * φ n * fourierCoeffSet K (n - m) * ⟪f, R.S (m - n) f⟫_ℂ =
      ∫ s, ((‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) * ((R.spMeasure f).real {θ | s + θ ∈ K} : ℂ) := by
  set μ := R.spMeasure f with hμ
  set F : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℂ := fun θ s =>
    ((‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) * K.indicator 1 (s + θ) with hF
  -- the left side is `∫ θ, ∫ s, F θ s`
  have h1 : ∑ m ∈ S, ∑ n ∈ S, conj (φ m) * φ n * fourierCoeffSet K (n - m) *
      ⟪f, R.S (m - n) f⟫_ℂ = ∫ θ, ∫ s, F θ s ∂volume ∂μ := by
    simp_rw [hF, integral_normSq_trigPoly_mul_indicator hK, R.inner_S_self]
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ =>
      (integrable_continuous_torus' (mFourier (m - n)).continuous _).const_mul _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun n _ =>
      (integrable_continuous_torus' (mFourier (m - n)).continuous _).const_mul _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul]
  -- Fubini
  have hmeas : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
        ((‖trigPoly S φ p.2‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.comp
        (((continuous_trigPoly S φ).comp continuous_snd).norm.pow 2)).measurable
    have h2 : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
        K.indicator (1 : UnitAddTorus (Fin d) → ℂ) (p.2 + p.1) :=
      (measurable_one.indicator hK).comp (measurable_snd.add measurable_fst)
    exact h1.mul h2
  set B : ℝ := (∑ n ∈ S, ‖φ n‖) ^ 2 with hB
  have hbound : ∀ θ s, ‖F θ s‖ ≤ B := by
    intro θ s
    have hP : ‖trigPoly S φ s‖ ≤ ∑ n ∈ S, ‖φ n‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul, norm_mFourier_apply, mul_one]
    simp only [hF, norm_mul]
    have hI : ‖K.indicator (1 : UnitAddTorus (Fin d) → ℂ) (s + θ)‖ ≤ 1 :=
      norm_indicator_one_le K _
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖trigPoly S φ s‖ ^ 2 * ‖K.indicator (1 : UnitAddTorus (Fin d) → ℂ) (s + θ)‖
        ≤ ‖trigPoly S φ s‖ ^ 2 * 1 := by gcongr
      _ ≤ B := by rw [mul_one, hB]; gcongr
  have hint : Integrable (Function.uncurry F) (μ.prod volume) :=
    (integrable_const B).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun p => hbound p.1 p.2)
  rw [h1, integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [hF]
  rw [integral_const_mul]
  congr 1
  have : ∫ θ, K.indicator (1 : UnitAddTorus (Fin d) → ℂ) (s + θ) ∂μ =
      ∫ θ, {θ | s + θ ∈ K}.indicator 1 θ ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    show K.indicator 1 (s + θ) = {θ | s + θ ∈ K}.indicator 1 θ
    by_cases h : s + θ ∈ K
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show θ ∈ {θ | s + θ ∈ K} from h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show θ ∉ {θ | s + θ ∈ K} from h)]
  rw [this, integral_indicator (measurableSet_translate hK s)]
  simp only [Pi.one_apply]
  rw [setIntegral_const, Complex.real_smul, mul_one]

/-- **The fiber estimate.** If the test-vector inequality holds for all finitely supported `φ`
and all `f`, then `‖𝟙_{K - s}(𝐃) - M‖ ≤ γ` for almost every `s`. -/
theorem ae_norm_spec_sub_le {K : Set (UnitAddTorus (Fin d))} (hK : MeasurableSet K)
    {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) {γ : ℝ} (hγ : 0 ≤ γ)
    (htest : ∀ (S : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) (f : H),
      ‖∑ m ∈ S, ∑ n ∈ S, conj (φ m) * φ n * fourierCoeffSet K (n - m) * ⟪f, R.S (m - n) f⟫_ℂ -
        ((∑ n ∈ S, ‖φ n‖ ^ 2 : ℝ) : ℂ) * ⟪f, M f⟫_ℂ‖ ≤ γ * (∑ n ∈ S, ‖φ n‖ ^ 2) * ‖f‖ ^ 2) :
    ∀ᵐ s, ‖R.spec {θ | s + θ ∈ K} - M‖ ≤ γ := by
  -- Step 1: for each `f`, the scalar estimate holds almost everywhere
  have hstep : ∀ f : H, ∀ᵐ s, |(R.spMeasure f).real {θ | s + θ ∈ K} - (⟪f, M f⟫_ℂ).re| ≤
      γ * ‖f‖ ^ 2 := by
    intro f
    set g : UnitAddTorus (Fin d) → ℝ := fun s =>
      (R.spMeasure f).real {θ | s + θ ∈ K} - (⟪f, M f⟫_ℂ).re with hg
    have hgm : Measurable g := (measurable_spMeasure_translate R hK f).sub_const _
    have hgB : ∀ s, |g s| ≤ (R.spMeasure f).real Set.univ + |(⟪f, M f⟫_ℂ).re| := by
      intro s
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (Set.subset_univ _)
    refine ae_abs_le_of_forall_trigPoly hgm hgB fun S φ => ?_
    have h1 := htest S φ f
    rw [toep_eq_integral R hK S φ f, ← integral_normSq_trigPoly S φ] at h1
    have hPc : Continuous fun s => ‖trigPoly S φ s‖ ^ 2 := (continuous_trigPoly S φ).norm.pow 2
    have hPi : Integrable (fun s => ‖trigPoly S φ s‖ ^ 2) :=
      hPc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hPgi : Integrable (fun s => ‖trigPoly S φ s‖ ^ 2 *
        (R.spMeasure f).real {θ | s + θ ∈ K}) := by
      refine hPi.mul_of_top_left ?_
      refine memLp_top_of_bound (measurable_spMeasure_translate R hK f).aestronglyMeasurable
        ((R.spMeasure f).real Set.univ) (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (Set.subset_univ _)
    have h2 : ((∫ s, ((‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) *
          ((R.spMeasure f).real {θ | s + θ ∈ K} : ℂ)) -
        ((∫ s, ‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) * ⟪f, M f⟫_ℂ).re =
          ∫ s, ‖trigPoly S φ s‖ ^ 2 * g s := by
      have e1 : ∀ s, ((‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) * ((R.spMeasure f).real {θ | s + θ ∈ K} : ℂ) =
          ((‖trigPoly S φ s‖ ^ 2 * (R.spMeasure f).real {θ | s + θ ∈ K} : ℝ) : ℂ) := by
        intro s; push_cast; ring
      simp_rw [e1]
      rw [integral_complex_ofReal, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
      simp only [hg, mul_sub]
      rw [integral_sub hPgi (hPi.mul_const _), integral_mul_const]
    calc |∫ s, ‖trigPoly S φ s‖ ^ 2 * g s| = |((∫ s, ((‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) *
          ((R.spMeasure f).real {θ | s + θ ∈ K} : ℂ)) -
          ((∫ s, ‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) * ⟪f, M f⟫_ℂ).re| := by rw [h2]
      _ ≤ ‖(∫ s, ((‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) * ((R.spMeasure f).real {θ | s + θ ∈ K} : ℂ)) -
          ((∫ s, ‖trigPoly S φ s‖ ^ 2 : ℝ) : ℂ) * ⟪f, M f⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ γ * (∫ s, ‖trigPoly S φ s‖ ^ 2) * ‖f‖ ^ 2 := h1
      _ = γ * ‖f‖ ^ 2 * ∫ s, ‖trigPoly S φ s‖ ^ 2 := by ring
  -- Step 2: simultaneously for a dense sequence
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq H
  have hall : ∀ᵐ s, ∀ i, |(R.spMeasure (u i)).real {θ | s + θ ∈ K} - (⟪u i, M (u i)⟫_ℂ).re| ≤
      γ * ‖u i‖ ^ 2 := ae_all_iff.2 fun i => hstep (u i)
  filter_upwards [hall] with s hs
  set T := R.spec {θ | s + θ ∈ K} - M with hT
  have hTsa : IsSelfAdjoint T :=
    (R.isStarProjection_spec (measurableSet_translate hK s)).isSelfAdjoint.sub hM
  have hTx : ∀ x, |(⟪x, T x⟫_ℂ).re| ≤ γ * ‖x‖ ^ 2 := by
    have hclosed : IsClosed {x : H | |(⟪x, T x⟫_ℂ).re| ≤ γ * ‖x‖ ^ 2} :=
      isClosed_le (Complex.continuous_re.comp (continuous_id.inner T.continuous)).abs
        (continuous_const.mul (continuous_norm.pow 2))
    have hsub : Set.range u ⊆ {x : H | |(⟪x, T x⟫_ℂ).re| ≤ γ * ‖x‖ ^ 2} := by
      rintro _ ⟨i, rfl⟩
      show |(⟪u i, T (u i)⟫_ℂ).re| ≤ γ * ‖u i‖ ^ 2
      rw [hT, sub_apply, inner_sub_right, Complex.sub_re,
        R.inner_spec_self (measurableSet_translate hK s), Complex.ofReal_re]
      exact hs i
    intro x
    exact closure_minimal hsub hclosed (hu x)
  -- Step 3: the norm of a self-adjoint operator is its numerical radius
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hTsa)]
  refine ciSup_le fun x => ?_
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, abs_div,
    abs_of_nonneg (sq_nonneg ‖x‖)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hγ]
  · have hxpos : 0 < ‖x‖ ^ 2 := by positivity
    rw [div_le_iff₀ hxpos, ← inner_re_symm]
    exact hTx x

end Spectral

/-! ### The Koopman representation on the hull -/

instance fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

section Koopman

variable {c : (Fin d → ℤ) → ℂ} {γ : ℝ} (ν : Measure (Hull c γ)) [IsProbabilityMeasure ν]
  (hν : ∀ k, MeasurePreserving (hullAct c γ k) ν ν)

/-- The operator `f ↦ f ∘ (shift by k)` on `L²(ν)`. -/
noncomputable def koopOp (k : Fin d → ℤ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ (hullAct c γ k) (hν k)).toContinuousLinearMap

theorem coeFn_koopOp (k : Fin d → ℤ) (f : Lp ℂ 2 ν) :
    koopOp ν hν k f =ᵐ[ν] f ∘ hullAct c γ k :=
  Lp.coeFn_compMeasurePreserving f (hν k)

/-- The Koopman representation of `ℤ^d` on `L²(ν)`. -/
noncomputable def koopman : UnitaryRepZd d (Lp ℂ 2 ν) where
  S := koopOp ν hν
  map_zero := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [coeFn_koopOp ν hν 0 f] with ω h
    rw [h, Function.comp_apply, hullAct_zero]
    rfl
  map_add := by
    intro k l
    ext1 f
    refine Lp.ext ?_
    have h1 := coeFn_koopOp ν hν (k + l) f
    have h2 := coeFn_koopOp ν hν k (koopOp ν hν l f)
    have h3 := (hν k).quasiMeasurePreserving.ae_eq_comp (coeFn_koopOp ν hν l f)
    filter_upwards [h1, h2, h3] with ω e1 e2 e3
    simp only [Function.comp_apply] at e1 e2 e3
    rw [ContinuousLinearMap.comp_apply, e2, e1, e3, ← hullAct_add, add_comm]
  norm_map k f := (Lp.compMeasurePreservingₗᵢ ℂ (hullAct c γ k) (hν k)).norm_map f

theorem koopman_S (k : Fin d → ℤ) : (koopman ν hν).S k = koopOp ν hν k := rfl

/-- The constant function `1`. -/
noncomputable def oneLp : Lp ℂ 2 ν := (memLp_const (1 : ℂ)).toLp fun _ => (1 : ℂ)

theorem koopman_oneLp (k : Fin d → ℤ) : (koopman ν hν).S k (oneLp ν) = oneLp ν := by
  rw [koopman_S]
  refine Lp.ext ?_
  have h0 : (oneLp ν : Hull c γ → ℂ) =ᵐ[ν] fun _ => (1 : ℂ) := (memLp_const (1 : ℂ)).coeFn_toLp
  filter_upwards [coeFn_koopOp ν hν k (oneLp ν), (hν k).quasiMeasurePreserving.ae_eq_comp h0, h0]
    with ω e1 e2 e3
  rw [e1, e2, e3]
  rfl

theorem oneLp_ne_zero : oneLp ν ≠ 0 := by
  intro h
  have h0 : (oneLp ν : Hull c γ → ℂ) =ᵐ[ν] fun _ => (1 : ℂ) := (memLp_const (1 : ℂ)).coeFn_toLp
  have h1 : ∀ᵐ ω ∂ν, (1 : ℂ) = 0 := by
    filter_upwards [h0, Lp.coeFn_zero ℂ 2 ν, (show (oneLp ν : Hull c γ → ℂ) =ᵐ[ν] (0 : Lp ℂ 2 ν)
      from by rw [h])] with ω e1 e2 e3
    rw [← e1, e3, e2]
    rfl
  have : (ae ν).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero ν)
  obtain ⟨ω, hω⟩ := h1.exists
  exact one_ne_zero hω

/-- The set of configurations containing `0`. -/
def zeroSet (c : (Fin d → ℤ) → ℂ) (γ : ℝ) : Set (Hull c γ) := {ω | ω.1 0 = true}

theorem measurableSet_coord (n : Fin d → ℤ) : MeasurableSet {ω : Hull c γ | ω.1 n = true} := by
  have hm : Measurable fun ω : Hull c γ => ω.1 n :=
    ((continuous_apply n).comp continuous_subtype_val).measurable
  exact hm (measurableSet_singleton true)

/-- The stationary projection: multiplication by `𝟙_{0 ∈ ω}`. -/
noncomputable def hullProj : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := indL2 ν (zeroSet c γ)

theorem isStarProjection_hullProj : IsStarProjection (hullProj ν) :=
  isStarProjection_indL2 (measurableSet_coord 0)

theorem ite_coord_eq_indicator (n : Fin d → ℤ) (X : Hull c γ → ℂ) :
    (fun ω : Hull c γ => if ω.1 n = true then X ω else 0) =
      {ω : Hull c γ | ω.1 n = true}.indicator X := by
  funext ω
  by_cases h : ω.1 n = true
  · rw [Set.indicator_of_mem (show ω ∈ {ω : Hull c γ | ω.1 n = true} from h)]
    simp [h]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω : Hull c γ | ω.1 n = true} from h)]
    simp [h]

/-- `∫ 𝟙_{n ∈ ω} |f(ω - n)|² dν(ω) = ⟪f, 𝟙_{0 ∈ ω} f⟫`, by invariance of `ν`. -/
theorem integral_coord_normSq (n : Fin d → ℤ) (f : Lp ℂ 2 ν) :
    ∫ ω, (if ω.1 n = true then ((‖((koopman ν hν).S (-n) f) ω‖ ^ 2 : ℝ) : ℂ) else 0) ∂ν =
      ⟪f, hullProj ν f⟫_ℂ := by
  set G : Hull c γ → ℂ := fun ω => if ω.1 0 = true then ((‖f ω‖ ^ 2 : ℝ) : ℂ) else 0 with hG
  set Hf : Hull c γ → ℂ := fun ω =>
    if ω.1 n = true then ((‖f (hullAct c γ (-n) ω)‖ ^ 2 : ℝ) : ℂ) else 0 with hHf
  have e1 : ⟪f, hullProj ν f⟫_ℂ = ∫ ω, G ω ∂ν := by
    have hz : MeasurableSet (zeroSet c γ) := measurableSet_coord 0
    rw [hullProj, indL2_of_measurableSet hz, inner_mulL2_self, integral_densMeasure]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hG]
    by_cases h : ω.1 0 = true
    · rw [Set.indicator_of_mem (show ω ∈ zeroSet c γ from h)]
      simp [h]
    · rw [Set.indicator_of_notMem (show ω ∉ zeroSet c γ from h)]
      simp [h]
  have e2 : ∫ ω, (if ω.1 n = true then ((‖((koopman ν hν).S (-n) f) ω‖ ^ 2 : ℝ) : ℂ) else 0) ∂ν =
      ∫ ω, Hf ω ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_koopOp ν hν (-n) f] with ω hω
    simp only [hHf, koopman_S, hω, Function.comp_apply]
  have e3 : ∫ ω, Hf ω ∂ν = ∫ ω, G ω ∂ν := by
    rw [← (hν n).integral_comp (measurableEmbedding_hullAct c γ n) Hf]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have h1 : (hullAct c γ n ω).1 n = ω.1 0 := by
      rw [hullAct_val, shift_apply, sub_self]
    simp only [hHf, hG, h1, hullAct_neg_hullAct]
  rw [e2, e3, e1]

/-- **The test-vector inequality** on the hull: integrating the form bound at `ω` against the
vectors `u_ω(n) = φ n f(ω - n)`. -/
theorem hull_test (S : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) (f : Lp ℂ 2 ν) :
    ‖∑ m ∈ S, ∑ n ∈ S, conj (φ m) * φ n * c (n - m) * ⟪f, (koopman ν hν).S (m - n) f⟫_ℂ -
      ((∑ n ∈ S, ‖φ n‖ ^ 2 : ℝ) : ℂ) * ⟪f, hullProj ν f⟫_ℂ‖ ≤
      γ * (∑ n ∈ S, ‖φ n‖ ^ 2) * ‖f‖ ^ 2 := by
  set U := koopman ν hν with hU
  set F : (Fin d → ℤ) → Lp ℂ 2 ν := fun n => U.S (-n) f with hF
  set u : Hull c γ → (Fin d → ℤ) → ℂ := fun ω n => φ n * F n ω with hu
  have hFF : ∀ m n, Integrable (fun ω => conj (F m ω) * F n ω) ν := by
    intro m n
    refine (L2.integrable_inner (𝕜 := ℂ) (F m) (F n)).congr (ae_of_all _ fun ω => ?_)
    simp only [RCLike.inner_apply]
    ring
  have hFsq : ∀ n, Integrable (fun ω => ‖F n ω‖ ^ 2) ν := fun n => integrable_norm_sq_Lp (F n)
  -- integrability
  have htoep_i : Integrable (fun ω => toepForm c S (u ω)) ν := by
    simp only [toepForm, hu]
    refine integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => ?_
    refine ((hFF m n).const_mul (conj (φ m) * φ n * c (n - m))).congr (ae_of_all _ fun ω => ?_)
    simp only [map_mul]
    ring
  have hdiag_term : ∀ n, Integrable
      (fun ω : Hull c γ => if ω.1 n = true then ((‖u ω n‖ ^ 2 : ℝ) : ℂ) else 0) ν := by
    intro n
    rw [ite_coord_eq_indicator n]
    refine Integrable.indicator ?_ (measurableSet_coord n)
    have : Integrable (fun ω => ‖φ n‖ ^ 2 * ‖F n ω‖ ^ 2) ν := (hFsq n).const_mul _
    refine this.ofReal.congr (ae_of_all _ fun ω => ?_)
    simp only [hu, norm_mul, mul_pow]
    rfl
  have hdiag_i : Integrable (fun ω : Hull c γ => diagForm ω.1 S (u ω)) ν := by
    simp only [diagForm]
    exact integrable_finsetSum _ fun n _ => hdiag_term n
  have hBi : Integrable (fun ω => γ * ∑ n ∈ S, ‖u ω n‖ ^ 2) ν := by
    have h0 : Integrable (fun ω => γ * ∑ n ∈ S, ‖φ n‖ ^ 2 * ‖F n ω‖ ^ 2) ν :=
      (integrable_finsetSum _ fun n _ => (hFsq n).const_mul (‖φ n‖ ^ 2)).const_mul γ
    refine h0.congr (ae_of_all _ fun ω => ?_)
    simp only [hu, norm_mul, mul_pow]
  -- the pointwise bound, integrated
  have h1 : ‖∫ ω, (toepForm c S (u ω) - diagForm ω.1 S (u ω)) ∂ν‖ ≤
      ∫ ω, γ * ∑ n ∈ S, ‖u ω n‖ ^ 2 ∂ν :=
    norm_integral_le_of_norm_le hBi (ae_of_all _ fun ω => ω.2 S (u ω))
  -- the three integrals
  have hT : ∫ ω, toepForm c S (u ω) ∂ν =
      ∑ m ∈ S, ∑ n ∈ S, conj (φ m) * φ n * c (n - m) * ⟪f, U.S (m - n) f⟫_ℂ := by
    simp only [toepForm, hu]
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => ?_]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_finsetSum _ fun n _ => ?_]
      · refine Finset.sum_congr rfl fun n _ => ?_
        have e : ∀ ω, conj (φ m * F m ω) * (φ n * F n ω) * c (n - m) =
            conj (φ m) * φ n * c (n - m) * (conj (F m ω) * F n ω) := by
          intro ω; simp only [map_mul]; ring
        simp_rw [e]
        rw [integral_const_mul]
        congr 1
        have hin : ⟪F m, F n⟫_ℂ = ∫ ω, conj (F m ω) * F n ω ∂ν := by
          rw [L2.inner_def]
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp only [RCLike.inner_apply]
          ring
        rw [← hin, hF, U.inner_S_S, neg_sub_neg]
      · refine ((hFF m n).const_mul (conj (φ m) * φ n * c (n - m))).congr
          (ae_of_all _ fun ω => ?_)
        simp only [map_mul]
        ring
    · refine ((hFF m n).const_mul (conj (φ m) * φ n * c (n - m))).congr (ae_of_all _ fun ω => ?_)
      simp only [map_mul]
      ring
  have hD : ∫ ω, diagForm ω.1 S (u ω) ∂ν =
      ((∑ n ∈ S, ‖φ n‖ ^ 2 : ℝ) : ℂ) * ⟪f, hullProj ν f⟫_ℂ := by
    simp only [diagForm]
    rw [integral_finsetSum _ fun n _ => hdiag_term n]
    have e2 : ∀ n, ∫ ω, (if ω.1 n = true then ((‖u ω n‖ ^ 2 : ℝ) : ℂ) else 0) ∂ν =
        ((‖φ n‖ ^ 2 : ℝ) : ℂ) * ⟪f, hullProj ν f⟫_ℂ := by
      intro n
      have e : ∀ ω : Hull c γ, (if ω.1 n = true then ((‖u ω n‖ ^ 2 : ℝ) : ℂ) else 0) =
          ((‖φ n‖ ^ 2 : ℝ) : ℂ) *
            (if ω.1 n = true then ((‖(U.S (-n) f) ω‖ ^ 2 : ℝ) : ℂ) else 0) := by
        intro ω
        by_cases h : ω.1 n = true
        · rw [ite_eq_left h, ite_eq_left h]
          simp only [hu, hF, norm_mul, mul_pow]
          push_cast
          ring
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      simp_rw [e]
      rw [integral_const_mul, integral_coord_normSq ν hν n f]
    rw [Finset.sum_congr rfl fun n _ => e2 n, ← Finset.sum_mul]
    push_cast
    rfl
  have hB : ∫ ω, γ * ∑ n ∈ S, ‖u ω n‖ ^ 2 ∂ν = γ * (∑ n ∈ S, ‖φ n‖ ^ 2) * ‖f‖ ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun n _ => ?_]
    · have e : ∀ n, ∫ ω, ‖u ω n‖ ^ 2 ∂ν = ‖φ n‖ ^ 2 * ‖f‖ ^ 2 := by
        intro n
        simp only [hu, norm_mul, mul_pow]
        rw [integral_const_mul, ← L2_norm_sq_eq_integral, hF, U.norm_map]
      simp_rw [e, ← Finset.sum_mul]
      ring
    · refine ((hFsq n).const_mul (‖φ n‖ ^ 2)).congr (ae_of_all _ fun ω => ?_)
      simp only [hu, norm_mul, mul_pow]
  rw [integral_sub htoep_i hdiag_i, hT, hD, hB] at h1
  exact h1

/-- **The fiber estimate on the hull**: for almost every `s` in the torus,
`‖𝟙_{K - s}(𝐃) - M‖ ≤ γ`, where `M` is multiplication by `𝟙_{0 ∈ ω}`. -/
theorem hull_fiber {K : Set (UnitAddTorus (Fin d))} (hK : MeasurableSet K) {γ : ℝ}
    (hγ : 0 ≤ γ) (ν : Measure (Hull (fourierCoeffSet K) γ)) [IsProbabilityMeasure ν]
    (hν : ∀ k, MeasurePreserving (hullAct (fourierCoeffSet K) γ k) ν ν) :
    ∀ᵐ s, ‖(koopman ν hν).spec {θ | s + θ ∈ K} - hullProj ν‖ ≤ γ :=
  ae_norm_spec_sub_le (koopman ν hν) hK (isStarProjection_hullProj ν).isSelfAdjoint hγ
    (hull_test ν hν)

end Koopman

end RieszBases
