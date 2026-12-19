module

public import RieszBases.Necessity.StationaryData
public import RieszBases.Geometry.RadialCone
public import RieszBases.Toolkit.Kato

@[expose] public section

/-!
# The convex body is a polytope: radial cones are closed (Section 8 of the paper)

`isClosed_radialCone_of_stationaryData` is Proposition 8.1 of the paper, proved from the output of
Proposition 7.1 (`StationaryData`). Given `x ∈ K` and `w ∈ closure (R_x K) \ R_x K`, we choose `v`
with `x + v ∈ Ω = interior K` such that the comparison estimate holds at all points
`z_{j,m} = x + (j+1)⁻¹ (w + (m+1)⁻¹ v)`, and compare the iterated strong limits `E₁ ≤ E₂` of the
spectral projections `𝟙_Ω(z_{j,m} + 𝐃)`. Both have distance at most `γ < 1` from `M_x`, so they
coincide by Kato's lemma, but `E₁ 𝟙 = 0` and `E₂ 𝟙 = 𝟙`.
-/

open MeasureTheory Filter Topology Set Metric

namespace RieszBases

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `t ↦ 1 / (t + 1)`. -/
local notation "τ " n:max => (1 / ((n : ℝ) + 1))

theorem tau_pos (n : ℕ) : 0 < τ n := by positivity

theorem tau_anti {n k : ℕ} (h : n ≤ k) : (τ k) ≤ τ n := by
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right h 1

theorem tendsto_tau : Tendsto (fun n : ℕ => τ n) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Points of a line between two given points lie on the segment between them. -/
theorem add_smul_mem_segment {p u : E} {t₁ t t₀ : ℝ} (h₁ : t₁ ≤ t) (h₀ : t ≤ t₀) :
    p + t • u ∈ segment ℝ (p + t₁ • u) (p + t₀ • u) := by
  rcases (h₁.trans h₀).eq_or_lt with heq | hlt
  · have ht : t = t₁ := le_antisymm (heq ▸ h₀) h₁
    rw [ht]
    exact left_mem_segment ℝ _ _
  · refine ⟨(t₀ - t) / (t₀ - t₁), (t - t₁) / (t₀ - t₁), div_nonneg (by linarith) (by linarith),
      div_nonneg (by linarith) (by linarith), by field_simp; ring, ?_⟩
    have hne : t₀ - t₁ ≠ 0 := by linarith
    have h1 : (t₀ - t) / (t₀ - t₁) + (t - t₁) / (t₀ - t₁) = 1 := by field_simp; ring
    have h2 : (t₀ - t) / (t₀ - t₁) * t₁ + (t - t₁) / (t₀ - t₁) * t₀ = t := by field_simp; ring
    calc ((t₀ - t) / (t₀ - t₁)) • (p + t₁ • u) + ((t - t₁) / (t₀ - t₁)) • (p + t₀ • u)
        = ((t₀ - t) / (t₀ - t₁) + (t - t₁) / (t₀ - t₁)) • p +
          ((t₀ - t) / (t₀ - t₁) * t₁ + (t - t₁) / (t₀ - t₁) * t₀) • u := by module
      _ = p + t • u := by rw [h1, h2, one_smul]

/-- Along the points `p + τ n • u`, membership in a convex set is eventually constant. -/
theorem eventually_or_eventually_not {U : Set E} (hU : Convex ℝ U) (p u : E) :
    (∀ᶠ n : ℕ in atTop, p + (τ n) • u ∈ U) ∨ (∀ᶠ n : ℕ in atTop, p + (τ n) • u ∉ U) := by
  by_cases h : ∃ᶠ n : ℕ in atTop, p + (τ n) • u ∈ U
  · left
    obtain ⟨n₀, hn₀⟩ := h.exists
    rw [eventually_atTop]
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨n₁, hn₁, hmem⟩ := frequently_atTop.1 h n
    exact hU.segment_subset hmem hn₀ (add_smul_mem_segment (tau_anti hn₁) (tau_anti hn))
  · right
    exact not_frequently.1 h

/-- A dichotomy turns "eventually `P n`" into the limit of `P n`. -/
theorem eventually_iff_of_dichotomy {P : ℕ → Prop}
    (h : (∀ᶠ n in atTop, P n) ∨ (∀ᶠ n in atTop, ¬ P n)) :
    ∀ᶠ n in atTop, (P n ↔ ∀ᶠ k in atTop, P k) := by
  rcases h with h | h
  · filter_upwards [h] with n hn
    exact ⟨fun _ => h, fun _ => hn⟩
  · filter_upwards [h] with n hn
    refine ⟨fun h' => absurd h' hn, fun h' => ?_⟩
    obtain ⟨k, hk1, hk2⟩ := (h'.and h).exists
    exact absurd hk1 hk2

theorem measurableSet_eventually {α : Type*} [MeasurableSpace α] {S : ℕ → Set α}
    (hS : ∀ n, MeasurableSet (S n)) : MeasurableSet {ξ | ∀ᶠ n in atTop, ξ ∈ S n} := by
  have : {ξ | ∀ᶠ n in atTop, ξ ∈ S n} = ⋃ N, ⋂ n, ⋂ (_ : N ≤ n), S n := by
    ext ξ
    simp [eventually_atTop]
  rw [this]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hS n

/-- If `p ∈ closure K`, `p + t • u ∈ interior K` and `0 < t' ≤ t`, then `p + t' • u ∈ interior K`. -/
theorem add_smul_mem_interior_of_le {K : Set E} (hK : Convex ℝ K) {p u : E} (hp : p ∈ closure K)
    {t t' : ℝ} (ht : p + t • u ∈ interior K) (ht' : 0 < t') (htt' : t' ≤ t) :
    p + t' • u ∈ interior K := by
  rcases htt'.eq_or_lt with rfl | hlt
  · exact ht
  have htpos : 0 < t := ht'.trans hlt
  apply hK.openSegment_closure_interior_subset_interior hp ht
  refine ⟨1 - t' / t, t' / t, by
    have : t' / t < 1 := (div_lt_one htpos).2 hlt
    linarith, div_pos ht' htpos, by ring, ?_⟩
  rw [smul_add, smul_smul, div_mul_cancel₀ _ htpos.ne', ← add_assoc, ← add_smul]
  simp

end Helpers

section Limits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A uniform norm bound passes to strong limits. -/
theorem norm_sub_le_of_tendsto {T S : ℕ → H →L[ℂ] H} {T₀ S₀ : H →L[ℂ] H} {γ : ℝ} (hγ : 0 ≤ γ)
    (hT : ∀ y, Tendsto (fun n => T n y) atTop (𝓝 (T₀ y)))
    (hS : ∀ y, Tendsto (fun n => S n y) atTop (𝓝 (S₀ y))) (hb : ∀ n, ‖T n - S n‖ ≤ γ) :
    ‖T₀ - S₀‖ ≤ γ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hγ fun y => ?_
  have hlim : Tendsto (fun n => (T n - S n) y) atTop (𝓝 ((T₀ - S₀) y)) := by
    simpa using (hT y).sub (hS y)
  exact le_of_tendsto' hlim.norm fun n =>
    ((T n - S n).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg y))

/-- Norm convergence of operators along a convergent sequence of parameters gives strong
convergence. -/
theorem tendsto_apply_of_continuous {X : Type*} [TopologicalSpace X] {M : X → H →L[ℂ] H}
    (hM : Continuous M) {z : ℕ → X} {z₀ : X} (hz : Tendsto z atTop (𝓝 z₀)) (y : H) :
    Tendsto (fun n => M (z n) y) atTop (𝓝 (M z₀ y)) :=
  ((continuous_eval_const y).tendsto (M z₀)).comp ((hM.tendsto z₀).comp hz)

end Limits

local notation "τ " n:max => (1 / ((n : ℝ) + 1))

/-- **Proposition 8.1** from the output of Proposition 7.1: all radial cones of a convex body are
closed. -/
theorem isClosed_radialCone_of_stationaryData {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKcv : Convex ℝ K) (hint : (interior K).Nonempty)
    (D : StationaryData (interior K)) : ∀ x ∈ K, IsClosed (radialCone K x) := by
  intro x hx
  set Ω := interior K with hΩ
  have hKcl : IsClosed K := hKc.isClosed
  have hΩopen : IsOpen Ω := isOpen_interior
  have hΩconv : Convex ℝ Ω := hKcv.interior
  have hclΩ : closure Ω = K := by
    rw [hΩ, hKcv.closure_interior_eq_closure_of_nonempty_interior hint, hKcl.closure_eq]
  have hcl : ∀ p ∈ K, p ∈ closure K := fun p hp => subset_closure hp
  rw [← closure_subset_iff_isClosed]
  intro w₀ hw₀
  by_contra hw₀R
  -- a ball around `x` inside `U`
  have hxU : x ∈ D.U := D.closure_subset_U (by rw [hclΩ]; exact hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 D.isOpen_U x hxU
  -- rescale `w₀` to a short vector `w`
  set a : ℝ := δ / (2 * (‖w₀‖ + 1)) with ha
  have ha0 : 0 < a := by positivity
  set w := a • w₀ with hw_def
  have hwsmall : ‖w‖ < δ / 2 := by
    rw [hw_def, norm_smul, Real.norm_of_nonneg ha0.le, ha]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg w₀]
  have hw : w ∈ closure (radialCone K x) :=
    map_mem_closure (f := fun u : EuclideanSpace ℝ (Fin d) => a • u) (continuous_const_smul a) hw₀
      fun u hu => smul_mem_radialCone hu ha0
  have hwR : w ∉ radialCone K x := by
    intro h
    have := smul_mem_radialCone h (inv_pos.2 ha0)
    rw [hw_def, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul] at this
    exact hw₀R this
  -- a vector `v` in `Ω - x` at which the comparison holds at all points `z_{j,m}`
  set zf : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun j m v => x + (τ j) • (w + (τ m) • v) with hzf
  set N : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | z ∈ D.U ∧ ¬ ‖D.proj {ξ | z + ξ ∈ Ω} - D.M z‖ ≤ D.γ} with hN
  have hN0 : volume N = 0 := by
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 D.norm_sub_le)
    simp only [hN, mem_ofPred_eq] at hz
    simp only [mem_ofPred_eq, not_imp]
    exact hz
  have hpre : ∀ j m, volume (zf j m ⁻¹' N) = 0 := by
    intro j m
    have hc : (τ j) * (τ m) ≠ 0 := (mul_pos (tau_pos j) (tau_pos m)).ne'
    have hzf' : ∀ v, zf j m v = (x + (τ j) • w) + ((τ j) * (τ m)) • v := by
      intro v; simp only [hzf]; module
    have : zf j m ⁻¹' N =
        (fun v => ((τ j) * (τ m)) • v) ⁻¹' ((fun y => (x + (τ j) • w) + y) ⁻¹' N) := by
      ext v
      simp only [mem_preimage, hzf']
    rw [this, Measure.addHaar_preimage_smul volume hc, measure_preimage_add, hN0, mul_zero]
  obtain ⟨v, hvΩ, hvsmall, hvgood⟩ :
      ∃ v, x + v ∈ Ω ∧ ‖v‖ < δ / 2 ∧ ∀ j m, zf j m v ∉ N := by
    by_contra hcon
    push Not at hcon
    have hsub : {v | x + v ∈ Ω ∧ ‖v‖ < δ / 2} ⊆ ⋃ j, ⋃ m, zf j m ⁻¹' N := by
      intro v hv
      obtain ⟨j, m, hjm⟩ := hcon v hv.1 hv.2
      exact mem_iUnion₂.2 ⟨j, m, hjm⟩
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin d) | x + v ∈ Ω ∧ ‖v‖ < δ / 2} :=
      (hΩopen.preimage (continuous_const.add continuous_id)).inter
        (isOpen_lt continuous_norm continuous_const)
    have hxcl : x ∈ closure Ω := by rw [hclΩ]; exact hx
    obtain ⟨y, hyΩ, hxy⟩ := Metric.mem_closure_iff.1 hxcl (δ / 2) (by positivity)
    have hne : ({v | x + v ∈ Ω ∧ ‖v‖ < δ / 2} : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
      ⟨y - x, by simpa using hyΩ, by rw [← dist_eq_norm, dist_comm]; exact hxy⟩
    have hpos := hopen.measure_pos volume hne
    have hnull : volume (⋃ j, ⋃ m, zf j m ⁻¹' N) = 0 :=
      measure_iUnion_null fun j => measure_iUnion_null fun m => hpre j m
    exact (measure_mono_null hsub hnull ▸ hpos).false
  have hτ1 : ∀ n : ℕ, τ n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hzU : ∀ j m, zf j m v ∈ D.U := by
    intro j m
    apply hball
    rw [mem_ball, dist_eq_norm]
    simp only [hzf, add_sub_cancel_left]
    have h1 : ‖(τ m) • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (tau_pos m).le]
      exact mul_le_of_le_one_left (norm_nonneg v) (hτ1 m)
    have h2 : ‖w + (τ m) • v‖ ≤ ‖w‖ + ‖v‖ := (norm_add_le _ _).trans (by linarith)
    have h3 : ‖(τ j) • (w + (τ m) • v)‖ = (τ j) * ‖w + (τ m) • v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (tau_pos j).le]
    calc ‖(τ j) • (w + (τ m) • v)‖ = (τ j) * ‖w + (τ m) • v‖ := h3
      _ ≤ 1 * (‖w‖ + ‖v‖) := mul_le_mul (hτ1 j) h2 (norm_nonneg _) zero_le_one
      _ < δ := by linarith
  have hgood : ∀ j m, ‖D.proj {ξ | zf j m v + ξ ∈ Ω} - D.M (zf j m v)‖ ≤ D.γ := by
    intro j m
    have := hvgood j m
    simp only [hN, mem_ofPred_eq, not_and, not_not] at this
    exact this (hzU j m)
  have hγ0 : 0 ≤ D.γ := (norm_nonneg _).trans (hgood 0 0)
  -- the sets
  set S : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun j m => {ξ | zf j m v + ξ ∈ Ω} with hS
  have hSmeas : ∀ j m, MeasurableSet (S j m) := fun j m =>
    (hΩopen.preimage (continuous_const.add continuous_id)).measurableSet
  set A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun j => {ξ | ∀ᶠ m in atTop, ξ ∈ S j m} with hA
  set Ainf : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ∀ᶠ j in atTop, ξ ∈ A j} with hAinf
  set B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m => {ξ | ∀ᶠ j in atTop, ξ ∈ S j m} with hB
  set Binf : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ∀ᶠ m in atTop, ξ ∈ B m} with hBinf
  have hAmeas : ∀ j, MeasurableSet (A j) := fun j => measurableSet_eventually (hSmeas j)
  have hAinfmeas : MeasurableSet Ainf := measurableSet_eventually hAmeas
  have hBmeas : ∀ m, MeasurableSet (B m) := fun m => measurableSet_eventually fun j => hSmeas j m
  have hBinfmeas : MeasurableSet Binf := measurableSet_eventually hBmeas
  -- rewriting the points
  have hzS₁ : ∀ j m ξ, zf j m v + ξ = (x + ξ + (τ j) • w) + (τ m) • ((τ j) • v) := by
    intro j m ξ; simp only [hzf]; module
  have hzS₂ : ∀ j m ξ, zf j m v + ξ = (x + ξ) + (τ j) • (w + (τ m) • v) := by
    intro j m ξ; simp only [hzf]; module
  -- monotonicity in `j`
  have hmono : ∀ ξ, x + ξ ∈ K → ∀ m j j', j ≤ j' → ξ ∈ S j m → ξ ∈ S j' m := by
    intro ξ hξ m j j' hjj' hmem
    have h1 : (x + ξ) + (τ j) • (w + (τ m) • v) ∈ Ω := by rw [← hzS₂]; exact hmem
    have h2 := add_smul_mem_interior_of_le hKcv (hcl _ hξ) h1 (tau_pos j') (tau_anti hjj')
    show zf j' m v + ξ ∈ Ω
    rw [hzS₂]; exact h2
  -- far from `K`, all `z_{j,m} + ξ` with large `j` are outside `Ω`
  have hout : ∀ ξ, x + ξ ∉ K → ∀ᶠ j in atTop, ∀ m, ξ ∉ S j m := by
    intro ξ hξ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hKcl.isOpen_compl _ hξ
    have hsmall : Tendsto (fun j : ℕ => (τ j) * (‖w‖ + ‖v‖)) atTop (𝓝 0) := by
      simpa using tendsto_tau.mul_const (‖w‖ + ‖v‖)
    filter_upwards [hsmall.eventually (gt_mem_nhds hε)] with j hj m hm
    have hmK : zf j m v + ξ ∈ K := interior_subset hm
    apply hball _ hmK
    rw [mem_ball, dist_eq_norm, hzS₂]
    have hτm : τ m ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc ‖x + ξ + (τ j) • (w + (τ m) • v) - (x + ξ)‖ = (τ j) * ‖w + (τ m) • v‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (tau_pos j).le]
      _ ≤ (τ j) * (‖w‖ + ‖v‖) := by
          apply mul_le_mul_of_nonneg_left _ (tau_pos j).le
          refine (norm_add_le _ _).trans ((add_le_add_iff_left _).2 ?_)
          rw [norm_smul, Real.norm_of_nonneg (tau_pos m).le]
          exact mul_le_of_le_one_left (norm_nonneg v) hτm
      _ < ε := hj
  -- convergence of the indicator functions
  have hC1 : ∀ j ξ, ∀ᶠ m in atTop, (ξ ∈ S j m ↔ ξ ∈ A j) := by
    intro j ξ
    refine eventually_iff_of_dichotomy (P := fun m => ξ ∈ S j m) ?_
    have := eventually_or_eventually_not hΩconv (x + ξ + (τ j) • w) ((τ j) • v)
    simpa only [hS, mem_ofPred_eq, hzS₁] using this
  have hC3 : ∀ m ξ, ∀ᶠ j in atTop, (ξ ∈ S j m ↔ ξ ∈ B m) := by
    intro m ξ
    refine eventually_iff_of_dichotomy (P := fun j => ξ ∈ S j m) ?_
    have := eventually_or_eventually_not hΩconv (x + ξ) (w + (τ m) • v)
    simpa only [hS, mem_ofPred_eq, hzS₂] using this
  have hC2 : ∀ ξ, ∀ᶠ j in atTop, (ξ ∈ A j ↔ ξ ∈ Ainf) := by
    intro ξ
    refine eventually_iff_of_dichotomy (P := fun j => ξ ∈ A j) ?_
    by_cases hξ : x + ξ ∈ K
    · by_cases hex : ∃ j₀, ξ ∈ A j₀
      · obtain ⟨j₀, hj₀⟩ := hex
        left
        rw [eventually_atTop]
        refine ⟨j₀, fun j hj => ?_⟩
        filter_upwards [hj₀] with m hm using hmono ξ hξ m j₀ j hj hm
      · right
        push Not at hex
        exact Eventually.of_forall hex
    · right
      filter_upwards [hout ξ hξ] with j hj
      intro hA'
      obtain ⟨m, hm⟩ := hA'.exists
      exact hj m hm
  have hC4 : ∀ ξ, ∀ᶠ m in atTop, (ξ ∈ B m ↔ ξ ∈ Binf) := by
    intro ξ
    refine eventually_iff_of_dichotomy (P := fun m => ξ ∈ B m) ?_
    by_cases hξ : x + ξ ∈ K
    · -- the cone of directions `u` with `x + ξ + t u ∈ Ω` for some `t > 0`
      set 𝒞 : Set (EuclideanSpace ℝ (Fin d)) := {u | ∃ t : ℝ, 0 < t ∧ (x + ξ) + t • u ∈ Ω} with h𝒞
      have h𝒞conv : Convex ℝ 𝒞 := by
        rintro u₁ ⟨t₁, ht₁, hu₁⟩ u₂ ⟨t₂, ht₂, hu₂⟩ a b ha hb hab
        set t := min t₁ t₂
        have htpos : 0 < t := lt_min ht₁ ht₂
        have h1 := add_smul_mem_interior_of_le hKcv (hcl _ hξ) hu₁ htpos (min_le_left _ _)
        have h2 := add_smul_mem_interior_of_le hKcv (hcl _ hξ) hu₂ htpos (min_le_right _ _)
        refine ⟨t, htpos, ?_⟩
        have := hΩconv h1 h2 ha hb hab
        convert this using 1
        obtain rfl : b = 1 - a := by linarith
        module
      have hiff : ∀ m, ξ ∈ B m ↔ w + (τ m) • v ∈ 𝒞 := by
        intro m
        constructor
        · intro hBm
          obtain ⟨j, hj⟩ := hBm.exists
          refine ⟨τ j, tau_pos j, ?_⟩
          rw [← hzS₂]; exact hj
        · rintro ⟨t, ht, htmem⟩
          obtain ⟨j₀, hj₀⟩ := (tendsto_tau.eventually (gt_mem_nhds ht)).exists
          rw [hB, mem_ofPred_eq, eventually_atTop]
          refine ⟨j₀, fun j hj => ?_⟩
          show zf j m v + ξ ∈ Ω
          rw [hzS₂]
          exact add_smul_mem_interior_of_le hKcv (hcl _ hξ) htmem (tau_pos j)
            ((tau_anti hj).trans hj₀.le)
      have := eventually_or_eventually_not h𝒞conv w v
      simpa only [hiff] using this
    · right
      refine Eventually.of_forall fun m hBm => ?_
      obtain ⟨j, hj1, hj2⟩ := (hBm.and (hout ξ hξ)).exists
      exact hj2 m hj1
  -- `Ainf ⊆ Binf`
  have hAB : Ainf ⊆ Binf := by
    intro ξ hξA
    have hξK : x + ξ ∈ K := by
      by_contra hξK
      obtain ⟨j, hj1, hj2⟩ := ((show ∀ᶠ j in atTop, ξ ∈ A j from hξA).and (hout ξ hξK)).exists
      obtain ⟨m, hm⟩ := hj1.exists
      exact hj2 m hm
    obtain ⟨j₀, hj₀⟩ := (show ∀ᶠ j in atTop, ξ ∈ A j from hξA).exists
    filter_upwards [hj₀] with m hm
    rw [hB, mem_ofPred_eq, eventually_atTop]
    exact ⟨j₀, fun j hj => hmono ξ hξK m j₀ j hj hm⟩
  -- `0 ∉ Ainf`
  have h0A : (0 : EuclideanSpace ℝ (Fin d)) ∉ Ainf := by
    have h0Aj : ∀ j, (0 : EuclideanSpace ℝ (Fin d)) ∉ A j := by
      intro j hj
      have hnot : x + (τ j) • w ∉ K := fun hmem => hwR ⟨τ j, tau_pos j, hmem⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hKcl.isOpen_compl _ hnot
      have hsmall : Tendsto (fun m : ℕ => (τ m) * ((τ j) * ‖v‖)) atTop (𝓝 0) := by
        simpa using tendsto_tau.mul_const ((τ j) * ‖v‖)
      obtain ⟨m, hm1, hm2⟩ := (hj.and (hsmall.eventually (gt_mem_nhds hε))).exists
      apply hball _ (interior_subset (show zf j m v + 0 ∈ Ω from hm1))
      rw [mem_ball, dist_eq_norm, hzS₁, add_zero]
      calc ‖x + (τ j) • w + (τ m) • ((τ j) • v) - (x + (τ j) • w)‖
          = (τ m) * ((τ j) * ‖v‖) := by
            rw [add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg (tau_pos m).le,
              Real.norm_of_nonneg (tau_pos j).le]
        _ < ε := hm2
    intro h
    obtain ⟨j, hj⟩ := (show ∀ᶠ j in atTop, (0 : EuclideanSpace ℝ (Fin d)) ∈ A j from h).exists
    exact h0Aj j hj
  -- `0 ∈ Binf`
  have h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ Binf := by
    set 𝒞 : Set (EuclideanSpace ℝ (Fin d)) := {u | ∃ t : ℝ, 0 < t ∧ x + t • u ∈ Ω} with h𝒞
    have h𝒞open : IsOpen 𝒞 := by
      rw [isOpen_iff_mem_nhds]
      rintro u ⟨t, ht, hu⟩
      have hcont : Continuous fun u' : EuclideanSpace ℝ (Fin d) => x + t • u' := by fun_prop
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (hΩopen.mem_nhds hu)] with u' hu'
      exact ⟨t, ht, hu'⟩
    have h𝒞smul : ∀ u ∈ 𝒞, ∀ a : ℝ, 0 < a → a • u ∈ 𝒞 := by
      rintro u ⟨t, ht, hu⟩ a ha
      exact ⟨t / a, div_pos ht ha, by rwa [smul_smul, div_mul_cancel₀ _ ha.ne']⟩
    have h𝒞add : ∀ u₁ ∈ 𝒞, ∀ u₂ ∈ 𝒞, u₁ + u₂ ∈ 𝒞 := by
      rintro u₁ ⟨t₁, ht₁, hu₁⟩ u₂ ⟨t₂, ht₂, hu₂⟩
      set t := min t₁ t₂
      have htpos : 0 < t := lt_min ht₁ ht₂
      have h1 := add_smul_mem_interior_of_le hKcv (hcl _ hx) hu₁ htpos (min_le_left _ _)
      have h2 := add_smul_mem_interior_of_le hKcv (hcl _ hx) hu₂ htpos (min_le_right _ _)
      refine ⟨t / 2, half_pos htpos, ?_⟩
      have := hΩconv h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      convert this using 1
      module
    have hv𝒞 : v ∈ 𝒞 := ⟨1, one_pos, by simpa using hvΩ⟩
    -- `w` lies in the closure of `𝒞`
    have hR𝒞 : radialCone K x ⊆ closure 𝒞 := by
      rintro u ⟨t, ht, hu⟩
      rw [← hclΩ] at hu
      obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hu
      have hmem : ∀ n, t⁻¹ • (y n - x) ∈ 𝒞 := fun n =>
        ⟨t, ht, by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]; exact hy n⟩
      have hlim' : Tendsto (fun n => t⁻¹ • (y n - x)) atTop (𝓝 (t⁻¹ • (x + t • u - x))) :=
        (hlim.sub_const x).const_smul t⁻¹
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hlim'
      exact mem_closure_of_tendsto hlim' (Eventually.of_forall hmem)
    have hw𝒞 : w ∈ closure 𝒞 := closure_minimal hR𝒞 isClosed_closure hw
    have hwv : ∀ m : ℕ, w + (τ m) • v ∈ 𝒞 := by
      intro m
      have hsv : (τ m) • v ∈ 𝒞 := h𝒞smul v hv𝒞 _ (tau_pos m)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h𝒞open _ hsv
      obtain ⟨w', hw', hww'⟩ := Metric.mem_closure_iff.1 hw𝒞 ε hε
      have h1 : (τ m) • v + (w - w') ∈ 𝒞 := by
        apply hball
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
        exact hww'
      have := h𝒞add w' hw' _ h1
      convert this using 1
      abel
    rw [hBinf, mem_ofPred_eq]
    refine Eventually.of_forall fun m => ?_
    obtain ⟨t, ht, htmem⟩ := hwv m
    obtain ⟨j₀, hj₀⟩ := (tendsto_tau.eventually (gt_mem_nhds ht)).exists
    rw [hB, mem_ofPred_eq, eventually_atTop]
    refine ⟨j₀, fun j hj => ?_⟩
    show zf j m v + 0 ∈ Ω
    rw [add_zero]
    have := add_smul_mem_interior_of_le hKcv (hcl _ hx) htmem (tau_pos j)
      ((tau_anti hj).trans hj₀.le)
    simpa only [hzf] using this
  -- norm estimates for the iterated limits
  have hzlim₁ : ∀ j, Tendsto (fun m => zf j m v) atTop (𝓝 (x + (τ j) • w)) := by
    intro j
    have : Tendsto (fun m : ℕ => x + (τ j) • (w + (τ m) • v)) atTop
        (𝓝 (x + (τ j) • (w + (0 : ℝ) • v))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.add (tendsto_tau.smul_const v)).const_smul _)
    simpa [hzf] using this
  have hzlim₂ : ∀ m, Tendsto (fun j => zf j m v) atTop (𝓝 x) := by
    intro m
    have : Tendsto (fun j : ℕ => x + (τ j) • (w + (τ m) • v)) atTop
        (𝓝 (x + (0 : ℝ) • (w + (τ m) • v))) :=
      tendsto_const_nhds.add (tendsto_tau.smul_const _)
    simpa [hzf] using this
  have hzlim₃ : Tendsto (fun j : ℕ => x + (τ j) • w) atTop (𝓝 x) := by
    have : Tendsto (fun j : ℕ => x + (τ j) • w) atTop (𝓝 (x + (0 : ℝ) • w)) :=
      tendsto_const_nhds.add (tendsto_tau.smul_const w)
    simpa using this
  have hEA : ∀ j, ‖D.proj (A j) - D.M (x + (τ j) • w)‖ ≤ D.γ := fun j =>
    norm_sub_le_of_tendsto hγ0
      (D.tendsto_proj (fun m => S j m) (A j) (hSmeas j) (hAmeas j) (hC1 j))
      (tendsto_apply_of_continuous D.continuous_M (hzlim₁ j)) (fun m => hgood j m)
  have hE₁ : ‖D.proj Ainf - D.M x‖ ≤ D.γ :=
    norm_sub_le_of_tendsto hγ0 (D.tendsto_proj A Ainf hAmeas hAinfmeas hC2)
      (tendsto_apply_of_continuous D.continuous_M hzlim₃) hEA
  have hEB : ∀ m, ‖D.proj (B m) - D.M x‖ ≤ D.γ := fun m =>
    norm_sub_le_of_tendsto hγ0
      (D.tendsto_proj (fun j => S j m) (B m) (fun j => hSmeas j m) (hBmeas m) (hC3 m))
      (tendsto_apply_of_continuous D.continuous_M (hzlim₂ m)) (fun j => hgood j m)
  have hE₂ : ‖D.proj Binf - D.M x‖ ≤ D.γ :=
    norm_sub_le_of_tendsto hγ0 (D.tendsto_proj B Binf hBmeas hBinfmeas hC4)
      (fun y => tendsto_const_nhds) hEB
  -- Kato's lemma gives `E₁ = E₂`, which contradicts `E₁ 𝟙 = 0`, `E₂ 𝟙 = 𝟙`
  have heq := Kato.eq_of_mul_eq_of_norm_sub_lt_one (D.isStarProjection_proj Ainf hAinfmeas)
    (D.isStarProjection_proj Binf hBinfmeas) (D.isStarProjection_M x)
    (D.proj_mul_proj Ainf Binf hAinfmeas hBinfmeas hAB) (hE₁.trans_lt D.γ_lt_one)
    (hE₂.trans_lt D.γ_lt_one)
  have h1 := D.proj_one_of_notMem Ainf hAinfmeas h0A
  have h2 := D.proj_one_of_mem Binf hBinfmeas h0B
  rw [heq, h2] at h1
  exact D.one_ne_zero h1

end RieszBases
