module

public import RieszBases.Spectral.Herglotz

@[expose] public section

/-!
# Invariant probability measures for actions of `ℤ^d` (Krylov–Bogolyubov)

A continuous action of `ℤ^d` on a compact metrizable space has an invariant Borel probability
measure: a cluster point of the averages `N^{-d} ∑_{n ∈ [0,N)^d} δ_{n • y₀}` is invariant, since the
boxes `[0,N)^d` form a Følner sequence (`tendsto_boxCount_div`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace RieszBases

variable {d : ℕ}

theorem card_latticeBox (N : ℕ) : (latticeBox (d := d) N).card = N ^ d := by
  rw [latticeBox, Fintype.card_piFinset]
  simp

theorem abs_sum_le_card_mul {α : Type*} (A : Finset α) (G : α → ℝ) {C : ℝ}
    (hG : ∀ m, |G m| ≤ C) : |∑ m ∈ A, G m| ≤ C * A.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ A, |G m| ≤ ∑ _m ∈ A, C := Finset.sum_le_sum fun m _ => hG m
    _ = C * A.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Shifting the box `[0,N)^d` by `k` changes a sum of terms bounded by `C` by at most
`2 C (N^d - boxCount N k)`. -/
theorem abs_sum_shift_sub_le (N : ℕ) (k : Fin d → ℤ) (G : (Fin d → ℤ) → ℝ) {C : ℝ}
    (hG : ∀ m, |G m| ≤ C) :
    |∑ n ∈ latticeBox N, G (k + n) - ∑ n ∈ latticeBox N, G n| ≤
      2 * C * ((N : ℝ) ^ d - boxCount N k) := by
  classical
  set t := latticeBox (d := d) N with ht
  set s := t.map (addLeftEmbedding k) with hs
  have hsum : ∑ n ∈ t, G (k + n) = ∑ m ∈ s, G m := by
    rw [hs, Finset.sum_map]
    rfl
  have hinter : s ∩ t = t.filter fun m => m - k ∈ t := by
    ext m
    simp only [hs, Finset.mem_inter, Finset.mem_map, addLeftEmbedding_apply, Finset.mem_filter]
    constructor
    · rintro ⟨⟨n, hn, rfl⟩, hm⟩
      exact ⟨hm, by simpa using hn⟩
    · rintro ⟨hm, hmk⟩
      exact ⟨⟨m - k, hmk, by abel⟩, hm⟩
  have hcs : s.card = N ^ d := by rw [hs, Finset.card_map, ht, card_latticeBox]
  have hct : t.card = N ^ d := card_latticeBox N
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [hinter] at h1
  rw [Finset.inter_comm, hinter] at h2
  have hbc : boxCount N k = (t.filter fun m => m - k ∈ t).card := rfl
  rw [← hbc, hcs] at h1
  rw [← hbc, hct] at h2
  have h1' : ((s \ t).card : ℝ) = (N : ℝ) ^ d - boxCount N k := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h1
    push_cast at this
    linarith
  have h2' : ((t \ s).card : ℝ) = (N : ℝ) ^ d - boxCount N k := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h2
    push_cast at this
    linarith
  rw [hsum, ← Finset.sum_sdiff_sub_sum_sdiff]
  calc |∑ m ∈ s \ t, G m - ∑ m ∈ t \ s, G m|
      ≤ |∑ m ∈ s \ t, G m| + |∑ m ∈ t \ s, G m| := abs_sub _ _
    _ ≤ C * (s \ t).card + C * (t \ s).card :=
        add_le_add (abs_sum_le_card_mul _ _ hG) (abs_sum_le_card_mul _ _ hG)
    _ = 2 * C * ((N : ℝ) ^ d - boxCount N k) := by rw [h1', h2']; ring

theorem continuous_integral_bcf_real {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (g : Y →ᵇ ℝ) :
    Continuous fun ν : FiniteMeasure Y => ∫ y, g y ∂(ν : Measure Y) := by
  rw [continuous_iff_continuousAt]
  intro ν
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id g

/-- **Krylov–Bogolyubov** for `ℤ^d`: a continuous action of `ℤ^d` on a nonempty compact
metrizable space has an invariant Borel probability measure. -/
theorem exists_invariant_probabilityMeasure {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (act : (Fin d → ℤ) → Y → Y) (hcont : ∀ k, Continuous (act k))
    (hadd : ∀ k l y, act (k + l) y = act k (act l y)) (y₀ : Y) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ∀ k, MeasurePreserving (act k) ν ν := by
  -- the averages over boxes
  set c : ℕ → ℝ≥0∞ := fun N => (((N + 1 : ℕ) : ℝ≥0∞) ^ d)⁻¹ with hc
  set μN : ℕ → Measure Y := fun N =>
    c N • ∑ n ∈ latticeBox (N + 1), Measure.dirac (act n y₀) with hμN
  have hc_ne : ∀ N, ((N + 1 : ℕ) : ℝ≥0∞) ^ d ≠ 0 := fun N => pow_ne_zero _ (by simp)
  have hc_top : ∀ N, ((N + 1 : ℕ) : ℝ≥0∞) ^ d ≠ ∞ := fun N => ENNReal.pow_ne_top (by simp)
  have huniv : ∀ N, μN N Set.univ = 1 := by
    intro N
    simp only [hμN, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      measure_univ, Finset.sum_const, card_latticeBox, nsmul_eq_mul, mul_one, smul_eq_mul, hc]
    have h := ENNReal.inv_mul_cancel (hc_ne N) (hc_top N)
    push_cast at h ⊢
    exact h
  have hprob : ∀ N, IsProbabilityMeasure (μN N) := fun N => ⟨huniv N⟩
  set νN : ℕ → FiniteMeasure Y := fun N => ⟨μN N, inferInstance⟩ with hνN
  have hmass : ∀ N, (νN N).mass = 1 := by
    intro N
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass]
    exact huniv N
  obtain ⟨ν₀, hν₀, hclus⟩ := (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace Y 1).exists_mapClusterPt
    (f := atTop) (u := νN) (tendsto_principal.2 (Eventually.of_forall hmass))
  have hν₀mass : ν₀.mass = 1 := hν₀
  -- integrals against the averages
  have hint : ∀ (g : Y →ᵇ ℝ) N, ∫ y, g y ∂(νN N : Measure Y) =
      (c N).toReal * ∑ n ∈ latticeBox (N + 1), g (act n y₀) := by
    intro g N
    change ∫ y, g y ∂(μN N) = _
    rw [hμN, integral_smul_measure, integral_finsetSum_measure (fun n _ => g.integrable _),
      smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun n _ => integral_dirac _ _
  -- invariance
  have hinv : ∀ k (g : Y →ᵇ ℝ), ∫ y, g (act k y) ∂(ν₀ : Measure Y) = ∫ y, g y ∂(ν₀ : Measure Y) := by
    intro k g
    set g' : Y →ᵇ ℝ := g.compContinuous ⟨act k, hcont k⟩ with hg'
    have hg'apply : ∀ y, g' y = g (act k y) := fun y => rfl
    set Φ : FiniteMeasure Y → ℝ := fun μ =>
      ∫ y, g' y ∂(μ : Measure Y) - ∫ y, g y ∂(μ : Measure Y) with hΦ
    have hΦc : Continuous Φ := (continuous_integral_bcf_real g').sub (continuous_integral_bcf_real g)
    have hlim : Tendsto (fun N => Φ (νN N)) atTop (𝓝 0) := by
      have hbound : ∀ N, |Φ (νN N)| ≤
          2 * ‖g‖ * (1 - (boxCount (N + 1) k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ d) := by
        intro N
        have hcN : (c N).toReal = (((N + 1 : ℕ) : ℝ) ^ d)⁻¹ := by
          rw [hc, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
        have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ d := by positivity
        simp only [hΦ]
        rw [hint g' N, hint g N, hcN]
        simp only [hg'apply]
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hpos)]
        have hs : ∑ n ∈ latticeBox (N + 1), g (act k (act n y₀)) =
            ∑ n ∈ latticeBox (N + 1), (fun m => g (act m y₀)) (k + n) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          show g (act k (act n y₀)) = g (act (k + n) y₀)
          rw [hadd]
        rw [hs]
        have h := abs_sum_shift_sub_le (N + 1) k (fun m => g (act m y₀)) (C := ‖g‖)
          (fun m => (Real.norm_eq_abs _).symm.le.trans (g.norm_coe_le_norm _))
        calc (((N + 1 : ℕ) : ℝ) ^ d)⁻¹ * |∑ n ∈ latticeBox (N + 1), g (act (k + n) y₀) -
              ∑ n ∈ latticeBox (N + 1), g (act n y₀)|
            ≤ (((N + 1 : ℕ) : ℝ) ^ d)⁻¹ * (2 * ‖g‖ * (((N + 1 : ℕ) : ℝ) ^ d -
              boxCount (N + 1) k)) := by
              gcongr
          _ = 2 * ‖g‖ * (1 - (boxCount (N + 1) k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ d) := by
              field_simp
      have hb : Tendsto (fun N : ℕ => 2 * ‖g‖ *
          (1 - (boxCount (N + 1) k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ d)) atTop (𝓝 0) := by
        have h3 := (tendsto_boxCount_div k).comp (tendsto_add_atTop_nat 1)
        have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub h3
        have h5 := h4.const_mul (2 * ‖g‖)
        simp only [sub_self, mul_zero] at h5
        refine h5.congr fun N => ?_
        simp
      exact squeeze_zero_norm (fun N => by rw [Real.norm_eq_abs]; exact hbound N) hb
    have h1 := hclus.tendsto_comp (hΦc.tendsto ν₀)
    have h1' : ClusterPt (Φ ν₀) (Filter.map (fun N => Φ (νN N)) atTop) := h1
    have h2 : Φ ν₀ = 0 := eq_of_nhds_neBot (h1'.mono hlim)
    simp only [hΦ, hg'apply] at h2
    linarith
  refine ⟨ν₀, ⟨?_⟩, fun k => ⟨(hcont k).measurable, ?_⟩⟩
  · rw [← FiniteMeasure.ennreal_mass, hν₀mass]
    simp
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (hcont k).aemeasurable g.continuous.aestronglyMeasurable]
    exact hinv k g

end RieszBases
