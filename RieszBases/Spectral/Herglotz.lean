module

public import Mathlib

@[expose] public section

/-!
# Herglotz's theorem on `ℤ^d`

A function `φ : ℤ^d → ℂ` is positive definite if `∑ₘ ∑ₙ conj(cₙ) cₘ φ(m - n) ≥ 0` for all finitely
supported `c`. Then `φ(k) = ∫ mFourier k dμ` for a finite Borel measure `μ` on the torus.

Proof: the Fejér densities `F_N(θ) = N^{-d} ∑_{m,n ∈ [0,N)^d} φ(m - n) mFourier(n - m)(θ)` are
nonnegative, their Fourier coefficients are `w_N(k) φ(k)` with `w_N(k) → 1`, and their total mass
is `φ(0)`. A cluster point of the measures `F_N dθ` (compactness of measures of fixed mass on a
compact space) has the required moments.
-/

open MeasureTheory Filter Topology UnitAddTorus
open scoped ComplexOrder ComplexConjugate ENNReal NNReal BoundedContinuousFunction

namespace RieszBases

/-- The normalised Haar measure on `ℝ/ℤ`, as in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`. -/
noncomputable local instance instMeasureSpaceUnitAddCircleHerglotz : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircleHerglotz :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasureUnitAddCircleHerglotz :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

/-- Positive-definite functions on `ℤ^d`. -/
def IsPosDefFun (φ : (Fin d → ℤ) → ℂ) : Prop :=
  ∀ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, conj (c n) * c m * φ (m - n)

/-- `∫ mFourier j = 1` if `j = 0` and `0` otherwise. -/
theorem integral_mFourier (j : Fin d → ℤ) :
    ∫ θ, mFourier j θ = if j = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.1 (orthonormal_mFourier (d := Fin d))) 0 j
  rw [MeasureTheory.L2.inner_def] at h
  rw [show (if j = 0 then (1 : ℂ) else 0) = if (0 : Fin d → ℤ) = j then 1 else 0 by
    by_cases hj : j = 0 <;> simp [hj, eq_comm], ← h]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mFourierLp (d := Fin d) 2 0, coeFn_mFourierLp (d := Fin d) 2 j] with θ h0 hj
  rw [h0, hj, mFourier_zero]
  simp

/-- The box `[0, N)^d` of lattice points. -/
def latticeBox (N : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) N

/-- The number of pairs in the box with difference `k`. -/
theorem card_pairs_sub_eq (N : ℕ) (k : Fin d → ℤ) :
    ((latticeBox N ×ˢ latticeBox N).filter fun p => p.1 - p.2 = k).card =
      ((latticeBox N).filter fun m => m - k ∈ latticeBox N).card := by
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨hp.1.1, ?_⟩
    rw [← hp.2]; simpa using hp.1.2
  · intro p hp q hq hpq
    simp only [Finset.mem_filter, Finset.mem_product] at hp hq
    ext1
    · exact hpq
    · have h1 := hp.2; have h2 := hq.2
      have : p.2 = p.1 - k := by rw [← h1]; abel
      have : q.2 = q.1 - k := by rw [← h2]; abel
      rw [‹p.2 = _›, ‹q.2 = _›, hpq]
  · intro m hm
    simp only [Finset.mem_filter] at hm
    exact ⟨(m, m - k), by simp [Finset.mem_filter, Finset.mem_product, hm.1, hm.2], rfl⟩

theorem filter_box_eq (N : ℕ) (k : Fin d → ℤ) :
    (latticeBox N).filter (fun m => m - k ∈ latticeBox N) =
      Fintype.piFinset fun i => Finset.Ico (max 0 (k i)) (min (N : ℤ) (N + k i)) := by
  ext m
  simp only [latticeBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico, Pi.sub_apply,
    max_le_iff, lt_min_iff]
  constructor
  · rintro ⟨h1, h2⟩ i
    have a := h1 i; have b := h2 i
    omega
  · intro h
    exact ⟨fun i => by have := h i; omega, fun i => by have := h i; omega⟩

/-- The number of `m ∈ [0,N)^d` with `m - k ∈ [0,N)^d`. -/
def boxCount (N : ℕ) (k : Fin d → ℤ) : ℕ :=
  ((latticeBox N).filter fun m => m - k ∈ latticeBox N).card

theorem boxCount_eq (N : ℕ) (k : Fin d → ℤ) :
    boxCount N k = ∏ i, (min (N : ℤ) (N + k i) - max 0 (k i)).toNat := by
  rw [boxCount, filter_box_eq, Fintype.card_piFinset]
  simp [Int.card_Ico]

theorem boxCount_zero (N : ℕ) : boxCount N (0 : Fin d → ℤ) = N ^ d := by
  rw [boxCount_eq]
  simp

theorem tendsto_boxCount_div (k : Fin d → ℤ) :
    Tendsto (fun N : ℕ => (boxCount N k : ℝ) / (N : ℝ) ^ d) atTop (𝓝 1) := by
  have hev : ∀ᶠ N : ℕ in atTop,
      (boxCount N k : ℝ) / (N : ℝ) ^ d = ∏ i : Fin d, (1 - ((k i).natAbs : ℝ) / N) := by
    filter_upwards [eventually_ge_atTop ((Finset.univ.sup fun i => (k i).natAbs) + 1)] with N hN
    have hN0 : (0 : ℝ) < N := by
      have : (1 : ℕ) ≤ N := le_trans (Nat.le_add_left 1 _) hN
      exact_mod_cast this
    have hk : ∀ i, (k i).natAbs < N := fun i =>
      lt_of_le_of_lt (Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i)) hN
    have hfac : ∀ i, (((min (N : ℤ) (N + k i) - max 0 (k i)).toNat : ℕ) : ℝ) =
        (N : ℝ) - (k i).natAbs := by
      intro i
      have hki := hk i
      have h1 : min (N : ℤ) (N + k i) - max 0 (k i) = (N : ℤ) - (k i).natAbs := by omega
      have h2 : (0 : ℤ) ≤ min (N : ℤ) (N + k i) - max 0 (k i) := by omega
      have h3 : (((min (N : ℤ) (N + k i) - max 0 (k i)).toNat : ℕ) : ℤ) =
          (N : ℤ) - (k i).natAbs := by rw [Int.toNat_of_nonneg h2, h1]
      have h4 : ((((min (N : ℤ) (N + k i) - max 0 (k i)).toNat : ℕ) : ℤ) : ℝ) =
          (((N : ℤ) - (k i).natAbs : ℤ) : ℝ) := by rw [h3]
      rw [Int.cast_natCast] at h4
      rw [h4]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [boxCount_eq, Nat.cast_prod]
    simp_rw [hfac]
    rw [show (N : ℝ) ^ d = ∏ _i : Fin d, (N : ℝ) by simp [Finset.prod_const],
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  refine (tendsto_congr' hev).2 ?_
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin d)) fun i _ =>
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat ((k i).natAbs : ℝ))
  simpa using h

/-- The Fejér density of `φ`. -/
noncomputable def fejer (φ : (Fin d → ℤ) → ℂ) (N : ℕ) (θ : UnitAddTorus (Fin d)) : ℂ :=
  ((((N : ℝ) ^ d)⁻¹ : ℝ) : ℂ) *
    ∑ m ∈ latticeBox N, ∑ n ∈ latticeBox N, φ (m - n) * mFourier (n - m) θ

theorem continuous_fejer (φ : (Fin d → ℤ) → ℂ) (N : ℕ) : Continuous (fejer φ N) := by
  unfold fejer
  fun_prop

theorem fejer_nonneg {φ : (Fin d → ℤ) → ℂ} (hφ : IsPosDefFun φ) (N : ℕ)
    (θ : UnitAddTorus (Fin d)) : 0 ≤ fejer φ N θ := by
  unfold fejer
  have h := hφ (latticeBox N) (fun m => mFourier (-m) θ)
  have heq : ∑ m ∈ latticeBox N, ∑ n ∈ latticeBox N, φ (m - n) * mFourier (n - m) θ =
      ∑ m ∈ latticeBox N, ∑ n ∈ latticeBox N,
        conj (mFourier (-n) θ) * mFourier (-m) θ * φ (m - n) := by
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [mFourier_neg, Complex.conj_conj, ← mFourier_add, ← sub_eq_add_neg]
    ring
  rw [heq]
  exact mul_nonneg (Complex.zero_le_real.2 (by positivity)) h

theorem fejer_eq_re {φ : (Fin d → ℤ) → ℂ} (hφ : IsPosDefFun φ) (N : ℕ)
    (θ : UnitAddTorus (Fin d)) : fejer φ N θ = ((fejer φ N θ).re : ℂ) := by
  have h := fejer_nonneg hφ N θ
  rw [Complex.nonneg_iff] at h
  exact Complex.ext rfl (by simp [← h.2])

theorem integrable_continuous_torus {g : UnitAddTorus (Fin d) → ℂ} (hg : Continuous g) :
    Integrable g := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

theorem integral_mFourier_mul_fejer (φ : (Fin d → ℤ) → ℂ) (N : ℕ) (k : Fin d → ℤ) :
    ∫ θ, mFourier k θ * fejer φ N θ =
      ((((boxCount N k : ℝ) / (N : ℝ) ^ d) : ℝ) : ℂ) * φ k := by
  have hpt : ∀ θ, mFourier k θ * fejer φ N θ = ((((N : ℝ) ^ d)⁻¹ : ℝ) : ℂ) *
      ∑ m ∈ latticeBox N, ∑ n ∈ latticeBox N, φ (m - n) * mFourier (k + (n - m)) θ := by
    intro θ
    simp only [fejer, Finset.mul_sum, mFourier_add]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have hint : ∀ m n : Fin d → ℤ, Integrable fun θ => φ (m - n) * mFourier (k + (n - m)) θ :=
    fun m n => integrable_continuous_torus (by fun_prop)
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hint m n]
  simp_rw [integral_finsetSum _ fun n _ => hint _ n, integral_const_mul, integral_mFourier]
  have hsum : ∑ m ∈ latticeBox N, ∑ n ∈ latticeBox N,
      φ (m - n) * (if k + (n - m) = 0 then (1 : ℂ) else 0) = (boxCount N k : ℂ) * φ k := by
    have h1 : ∀ m n : Fin d → ℤ, φ (m - n) * (if k + (n - m) = 0 then (1 : ℂ) else 0) =
        if m - n = k then φ k else 0 := by
      intro m n
      by_cases h : m - n = k
      · have : k + (n - m) = 0 := by rw [← h]; abel
        simp [h, this]
      · have : k + (n - m) ≠ 0 := fun h' =>
          h (by rw [← sub_eq_zero, show m - n - k = -(k + (n - m)) by abel, h', neg_zero])
        simp [h, this]
    simp_rw [h1]
    rw [← Finset.sum_product' (f := fun m n => if m - n = k then φ k else 0),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [boxCount, ← card_pairs_sub_eq]
  rw [hsum]
  push_cast
  ring

/-- The measure `F_N dθ`. -/
noncomputable def fejerMeasure (φ : (Fin d → ℤ) → ℂ) (N : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  volume.withDensity fun θ => (((fejer φ N θ).re.toNNReal : ℝ≥0) : ℝ≥0∞)

theorem measurable_fejer_re_toNNReal (φ : (Fin d → ℤ) → ℂ) (N : ℕ) :
    Measurable fun θ => (fejer φ N θ).re.toNNReal :=
  (Complex.continuous_re.comp (continuous_fejer φ N)).measurable.real_toNNReal

instance (φ : (Fin d → ℤ) → ℂ) (N : ℕ) : IsFiniteMeasure (fejerMeasure φ N) := by
  have hint : Integrable fun θ => (fejer φ N θ).re :=
    (Complex.continuous_re.comp (continuous_fejer φ N)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact isFiniteMeasure_withDensity_ofReal hint.2

theorem integral_fejerMeasure {φ : (Fin d → ℤ) → ℂ} (hφ : IsPosDefFun φ) (N : ℕ)
    (g : UnitAddTorus (Fin d) → ℂ) :
    ∫ θ, g θ ∂(fejerMeasure φ N) = ∫ θ, g θ * fejer φ N θ := by
  rw [fejerMeasure, integral_withDensity_eq_integral_smul (measurable_fejer_re_toNNReal φ N)]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  have h0 : 0 ≤ (fejer φ N θ).re := (Complex.nonneg_iff.1 (fejer_nonneg hφ N θ)).1
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, Complex.real_smul, fejer_eq_re hφ N θ]
  simp only [Complex.ofReal_re]
  ring

theorem continuous_integral_bcf (g : UnitAddTorus (Fin d) →ᵇ ℂ) :
    Continuous fun ν : FiniteMeasure (UnitAddTorus (Fin d)) => ∫ θ, g θ ∂(ν : Measure _) := by
  rw [continuous_iff_continuousAt]
  intro ν
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 tendsto_id g

/-- **Herglotz's theorem** on `ℤ^d`. -/
theorem herglotz {φ : (Fin d → ℤ) → ℂ} (hφ : IsPosDefFun φ) :
    ∃ μ : Measure (UnitAddTorus (Fin d)), IsFiniteMeasure μ ∧
      ∀ k, φ k = ∫ θ, mFourier k θ ∂μ := by
  set ν : ℕ → FiniteMeasure (UnitAddTorus (Fin d)) :=
    fun N => ⟨fejerMeasure φ (N + 1), inferInstance⟩ with hν
  -- the integrals of the monomials
  have hmom : ∀ N k, ∫ θ, mFourier k θ ∂(ν N : Measure _) =
      ((((boxCount (N + 1) k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ d) : ℝ) : ℂ) * φ k := by
    intro N k
    change ∫ θ, mFourier k θ ∂(fejerMeasure φ (N + 1)) = _
    rw [integral_fejerMeasure hφ, integral_mFourier_mul_fejer]
  -- all masses are equal
  have hreal : ∀ N, (ν N : Measure (UnitAddTorus (Fin d))).real Set.univ = (φ 0).re := by
    intro N
    have h1 := hmom N 0
    have hN : ((N + 1 : ℕ) : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
    rw [boxCount_zero, Nat.cast_pow, div_self hN, Complex.ofReal_one, one_mul,
      mFourier_zero] at h1
    simp only [ContinuousMap.one_apply, integral_const, Complex.real_smul, mul_one] at h1
    have h2 := congrArg Complex.re h1
    simpa using h2
  have hmass : ∀ N, (ν N).mass = (ν 0).mass := by
    have h : ∀ N, ((ν N).mass : ℝ) = (φ 0).re := by
      intro N
      rw [← hreal N, Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    intro N
    exact NNReal.eq ((h N).trans (h 0).symm)
  obtain ⟨μ₀, -, hclus⟩ := (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace
      (UnitAddTorus (Fin d)) (ν 0).mass).exists_mapClusterPt (f := atTop) (u := ν)
      (tendsto_principal.2 (Eventually.of_forall fun N => hmass N))
  refine ⟨μ₀, inferInstance, fun k => ?_⟩
  set g : UnitAddTorus (Fin d) →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact (mFourier k)
    with hg
  have h1 := hclus.tendsto_comp ((continuous_integral_bcf g).tendsto μ₀)
  have h2 : Tendsto (fun N => ∫ θ, g θ ∂(ν N : Measure _)) atTop (𝓝 (φ k)) := by
    have hgk : ∀ θ, g θ = mFourier k θ := fun θ => rfl
    simp only [hgk, hmom]
    have h3 := (tendsto_boxCount_div k).comp (tendsto_add_atTop_nat 1)
    have h4 := ((Complex.continuous_ofReal.tendsto 1).comp h3).mul_const (φ k)
    simpa [Function.comp_def] using h4
  have h1' : ClusterPt (∫ θ, g θ ∂(μ₀ : Measure _))
      (Filter.map (fun N => ∫ θ, g θ ∂(ν N : Measure _)) atTop) := h1
  have h5 : (∫ θ, g θ ∂(μ₀ : Measure _)) = φ k := eq_of_nhds_neBot (h1'.mono h2)
  rw [← h5]
  rfl

end RieszBases
