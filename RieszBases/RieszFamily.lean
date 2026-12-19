module

public import RieszBases.Basic

@[expose] public section

/-!
# Riesz bases of `L²(μ)` given by families of functions

To transfer the property "admits a Riesz basis of exponentials" between different sets and
measure spaces, we work with an arbitrary measure `μ` on an arbitrary measurable space `X` and an
arbitrary family `φ : ι → X → ℂ` of functions.

* `IsRieszBasisLp μ φ` is the verbatim analogue of `IsRieszBasisOfExponentials` (the functions
  `φ i` are represented by elements of `Lp ℂ 2 μ`, their span is dense, and Riesz bounds hold).
* `IsRieszFamily μ φ` is an equivalent formulation phrased only with functions and integrals:
  completeness means that every `f ∈ L²(μ)` orthogonal to all `φ i` vanishes a.e., and the Riesz
  bounds are stated with `∫ ‖∑ c_i φ_i‖²`.

Main results:
* `isRieszBasisLp_iff_isRieszFamily`: the two notions agree;
* `isRieszBasisOfExponentials_iff`: `IsRieszBasisOfExponentials K Λ` is
  `IsRieszFamily (volume.restrict K) (fun ξ : Λ => e ξ)`;
* transfer lemmas: `isRieszFamily_map_iff` (push-forward along a measurable embedding),
  `isRieszFamily_smul_measure_iff` (scaling the measure), `IsRieszFamily.comp_equiv`
  (reindexing), `isRieszFamily_mul_unimodular_iff` (multiplying by unimodular constants),
  `IsRieszFamily.congr_ae` (changing the functions on null sets);
* `isRieszBasisLp_of_orthonormal`: an orthonormal family with dense span is a Riesz basis.
-/

open MeasureTheory Set Submodule Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace RieszBases

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ι ι' : Type*}

/-- `Lp`-level Riesz basis property of a family of functions in `L²(μ)`; this is the verbatim
analogue of `IsRieszBasisOfExponentials` for an arbitrary measure and family. -/
def IsRieszBasisLp (μ : Measure X) (φ : ι → X → ℂ) : Prop :=
  Countable ι ∧
  ∃ E : ι → Lp ℂ 2 μ,
    (∀ i, E i =ᵐ[μ] φ i) ∧
    Dense (span ℂ (Set.range E) : Set (Lp ℂ 2 μ)) ∧
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ (S : Finset ι) (c : ι → ℂ),
      α * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ S, c i • E i‖ ^ 2 ∧
      ‖∑ i ∈ S, c i • E i‖ ^ 2 ≤ β * ∑ i ∈ S, ‖c i‖ ^ 2

/-- Function-level Riesz bounds `α ∑ |c_i|² ≤ ∫ |∑ c_i φ_i|² dμ ≤ β ∑ |c_i|²`. -/
def RieszBounds (μ : Measure X) (φ : ι → X → ℂ) (α β : ℝ) : Prop :=
  ∀ (S : Finset ι) (c : ι → ℂ),
    α * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ∫ x, ‖∑ i ∈ S, c i * φ i x‖ ^ 2 ∂μ ∧
    ∫ x, ‖∑ i ∈ S, c i * φ i x‖ ^ 2 ∂μ ≤ β * ∑ i ∈ S, ‖c i‖ ^ 2

/-- Function-level completeness: every `f ∈ L²(μ)` orthogonal to all `φ i` vanishes a.e. -/
def IsCompleteIn (μ : Measure X) (φ : ι → X → ℂ) : Prop :=
  ∀ f : X → ℂ, MemLp f 2 μ → (∀ i, ∫ x, conj (φ i x) * f x ∂μ = 0) → f =ᵐ[μ] 0

/-- Function-level formulation of "`φ` is a Riesz basis of `L²(μ)`". -/
structure IsRieszFamily (μ : Measure X) (φ : ι → X → ℂ) : Prop where
  countable : Countable ι
  memLp : ∀ i, MemLp (φ i) 2 μ
  complete : IsCompleteIn μ φ
  bounds : ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ RieszBounds μ φ α β

section Bridge

variable {μ : Measure X}

theorem L2_norm_sq_eq_integral (F : Lp ℂ 2 μ) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have : ∀ x, (inner ℂ (F x) (F x) : ℂ) = ((‖F x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [RCLike.inner_apply, Complex.mul_conj']; push_cast; ring
  simp_rw [this]
  rw [integral_complex_ofReal]
  simp

theorem norm_sum_smul_sq (E : ι → Lp ℂ 2 μ) (φ : ι → X → ℂ) (hE : ∀ i, E i =ᵐ[μ] φ i)
    (S : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ S, c i • E i‖ ^ 2 = ∫ x, ‖∑ i ∈ S, c i * φ i x‖ ^ 2 ∂μ := by
  rw [L2_norm_sq_eq_integral]
  apply integral_congr_ae
  have h1 := Lp.coeFn_fun_finsetSum S (fun i => c i • E i)
  have h2 : ∀ᵐ x ∂μ, ∀ i ∈ S, (c i • E i) x = c i * φ i x := by
    rw [eventually_all_finset]
    intro i _
    filter_upwards [Lp.coeFn_smul (c i) (E i), hE i] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [hx1]
  rw [Finset.sum_congr rfl hx2]

theorem dense_span_iff_isCompleteIn (E : ι → Lp ℂ 2 μ) (φ : ι → X → ℂ)
    (hE : ∀ i, E i =ᵐ[μ] φ i) :
    Dense (span ℂ (Set.range E) : Set (Lp ℂ 2 μ)) ↔ IsCompleteIn μ φ := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  have key : ∀ (F : Lp ℂ 2 μ) i, ⟪E i, F⟫_ℂ = ∫ x, conj (φ i x) * F x ∂μ := by
    intro F i
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hE i] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  have hmem : ∀ F : Lp ℂ 2 μ, F ∈ (span ℂ (range E))ᗮ ↔ ∀ i, ⟪E i, F⟫_ℂ = 0 := by
    intro F
    constructor
    · intro hF i
      exact Submodule.inner_right_of_mem_orthogonal (subset_span (Set.mem_range_self i)) hF
    · intro hF
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hF i
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  constructor
  · intro h f hf horth
    have h0 : hf.toLp f = 0 := by
      refine h _ ((hmem _).2 fun i => ?_)
      rw [key, ← horth i]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
    exact hf.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 h0)
  · intro h F hF
    rw [Lp.eq_zero_iff_ae_eq_zero]
    refine h F (Lp.memLp F) fun i => ?_
    rw [← key]
    exact (hmem F).1 hF i

theorem isRieszBasisLp_iff_isRieszFamily (μ : Measure X) (φ : ι → X → ℂ) :
    IsRieszBasisLp μ φ ↔ IsRieszFamily μ φ := by
  constructor
  · rintro ⟨hc, E, hE, hD, α, β, hα, hαβ, hb⟩
    refine ⟨hc, fun i => (Lp.memLp (E i)).ae_eq (hE i), (dense_span_iff_isCompleteIn E φ hE).1 hD,
      α, β, hα, hαβ, fun S c => ?_⟩
    rw [← norm_sum_smul_sq E φ hE S c]
    exact hb S c
  · rintro ⟨hc, hm, hcomp, α, β, hα, hαβ, hb⟩
    refine ⟨hc, fun i => (hm i).toLp (φ i), fun i => (hm i).coeFn_toLp,
      (dense_span_iff_isCompleteIn _ φ (fun i => (hm i).coeFn_toLp)).2 hcomp, α, β, hα, hαβ,
      fun S c => ?_⟩
    rw [norm_sum_smul_sq _ φ (fun i => (hm i).coeFn_toLp) S c]
    exact hb S c

/-- `IsRieszBasisOfExponentials K Λ` in terms of `IsRieszBasisLp`. -/
theorem isRieszBasisOfExponentials_iff_isRieszBasisLp {d : ℕ}
    (K Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsRieszBasisOfExponentials K Λ ↔
      IsRieszBasisLp (volume.restrict K) (fun ξ : Λ => e (ξ : EuclideanSpace ℝ (Fin d))) := by
  unfold IsRieszBasisOfExponentials IsRieszBasisLp
  rw [Set.countable_coe_iff]
  rfl

/-- `IsRieszBasisOfExponentials K Λ` in terms of `IsRieszFamily`. -/
theorem isRieszBasisOfExponentials_iff {d : ℕ} (K Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsRieszBasisOfExponentials K Λ ↔
      IsRieszFamily (volume.restrict K) (fun ξ : Λ => e (ξ : EuclideanSpace ℝ (Fin d))) := by
  rw [isRieszBasisOfExponentials_iff_isRieszBasisLp, isRieszBasisLp_iff_isRieszFamily]

/-- An orthonormal family in `L²(μ)` whose span is dense is a Riesz basis (with bounds `1, 1`). -/
theorem isRieszBasisLp_of_orthonormal [Countable ι] {E : ι → Lp ℂ 2 μ} (hE : Orthonormal ℂ E)
    (hD : (span ℂ (Set.range E)).topologicalClosure = ⊤) {φ : ι → X → ℂ}
    (hφ : ∀ i, E i =ᵐ[μ] φ i) : IsRieszBasisLp μ φ := by
  refine ⟨inferInstance, E, hφ, Submodule.dense_iff_topologicalClosure_eq_top.2 hD, 1, 1, one_pos,
    le_rfl, fun S c => ?_⟩
  have : ‖∑ i ∈ S, c i • E i‖ ^ 2 = ∑ i ∈ S, ‖c i‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hE.inner_sum c c S]
    simp_rw [Complex.conj_mul']
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_cast
  rw [this, one_mul]
  exact ⟨le_rfl, le_rfl⟩

end Bridge

section Transfer

variable {μ : Measure X}

/-- Push-forward along a measurable embedding. -/
theorem isRieszFamily_map_iff {T : X → Y} (hT : MeasurableEmbedding T) (φ : ι → Y → ℂ) :
    IsRieszFamily (μ.map T) φ ↔ IsRieszFamily μ (fun i => φ i ∘ T) := by
  have hint : ∀ g : Y → ℂ, ∫ y, g y ∂(μ.map T) = ∫ x, g (T x) ∂μ := fun g => hT.integral_map g
  have hintR : ∀ g : Y → ℝ, ∫ y, g y ∂(μ.map T) = ∫ x, g (T x) ∂μ := fun g => hT.integral_map g
  constructor
  · rintro ⟨hc, hm, hcomp, α, β, hα, hαβ, hb⟩
    refine ⟨hc, fun i => hT.memLp_map_measure_iff.1 (hm i), ?_, α, β, hα, hαβ, fun S c => ?_⟩
    · intro f hf horth
      classical
      set g : Y → ℂ := Function.extend T f 0 with hg_def
      have hgT : g ∘ T = f := funext fun x => hT.injective.extend_apply f 0 x
      have hg : MemLp g 2 (μ.map T) := hT.memLp_map_measure_iff.2 (hgT ▸ hf)
      have h0 := hcomp g hg fun i => by
        rw [hint]
        refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (horth i)
        simp only [Function.comp_apply]
        rw [← congrFun hgT x, Function.comp_apply]
      have h1 := hT.ae_map_iff.1 h0
      filter_upwards [h1] with x hx
      rw [← congrFun hgT x]
      exact hx
    · have := hb S c
      rwa [hintR] at this
  · rintro ⟨hc, hm, hcomp, α, β, hα, hαβ, hb⟩
    refine ⟨hc, fun i => hT.memLp_map_measure_iff.2 (hm i), ?_, α, β, hα, hαβ, fun S c => ?_⟩
    · intro g hg horth
      have hgT := hT.memLp_map_measure_iff.1 hg
      have h0 := hcomp (g ∘ T) hgT fun i => by
        rw [← horth i, hint]
        rfl
      exact hT.ae_map_iff.2 h0
    · rw [hintR]
      exact hb S c

/-- Scaling the measure by a positive finite constant. -/
theorem isRieszFamily_smul_measure_iff {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (φ : ι → X → ℂ) :
    IsRieszFamily (c • μ) φ ↔ IsRieszFamily μ φ := by
  have hmem : ∀ f : X → ℂ, MemLp f 2 (c • μ) ↔ MemLp f 2 μ := by
    intro f
    refine ⟨fun h => ?_, fun h => h.smul_measure hc⟩
    have := h.smul_measure (c := c⁻¹) (ENNReal.inv_ne_top.2 hc0)
    rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul] at this
  have hpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  constructor
  · rintro ⟨hcount, hm, hcomp, α, β, hα, hαβ, hb⟩
    refine ⟨hcount, fun i => (hmem _).1 (hm i), ?_, α / c.toReal, β / c.toReal,
      div_pos hα hpos, div_le_div_of_nonneg_right hαβ hpos.le, fun S c' => ?_⟩
    · intro f hf horth
      have := hcomp f ((hmem f).2 hf) fun i => by rw [integral_smul_measure, horth i, smul_zero]
      rwa [EventuallyEq, Measure.ae_ennreal_smul_measure_eq hc0] at this
    · have h := hb S c'
      rw [integral_smul_measure, smul_eq_mul] at h
      constructor
      · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
        linarith [h.1]
      · rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        linarith [h.2]
  · rintro ⟨hcount, hm, hcomp, α, β, hα, hαβ, hb⟩
    refine ⟨hcount, fun i => (hmem _).2 (hm i), ?_, c.toReal * α, c.toReal * β,
      mul_pos hpos hα, mul_le_mul_of_nonneg_left hαβ hpos.le, fun S c' => ?_⟩
    · intro f hf horth
      have := hcomp f ((hmem f).1 hf) fun i => by
        have := horth i
        rw [integral_smul_measure] at this
        exact (smul_eq_zero.1 this).resolve_left hpos.ne'
      rwa [EventuallyEq, Measure.ae_ennreal_smul_measure_eq hc0]
    · have h := hb S c'
      rw [integral_smul_measure, smul_eq_mul]
      constructor
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h.1 hpos.le
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h.2 hpos.le

theorem IsRieszFamily.congr_measure {ν : Measure X} {φ : ι → X → ℂ} (h : IsRieszFamily μ φ)
    (hμν : μ = ν) : IsRieszFamily ν φ :=
  hμν ▸ h

/-- Reindexing along an equivalence. -/
theorem IsRieszFamily.comp_equiv {φ : ι → X → ℂ} (h : IsRieszFamily μ φ) (σ : ι' ≃ ι) :
    IsRieszFamily μ (fun j => φ (σ j)) := by
  obtain ⟨hc, hm, hcomp, α, β, hα, hαβ, hb⟩ := h
  refine ⟨σ.injective.countable, fun j => hm (σ j), ?_, α, β, hα, hαβ, fun S c => ?_⟩
  · intro f hf horth
    exact hcomp f hf fun i => by simpa using horth (σ.symm i)
  · have := hb (S.map σ.toEmbedding) (fun i => c (σ.symm i))
    simpa [Finset.sum_map] using this

/-- Multiplying each function by a unimodular constant. -/
theorem IsRieszFamily.mul_unimodular {φ : ι → X → ℂ} (h : IsRieszFamily μ φ) (u : ι → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) : IsRieszFamily μ (fun i x => u i * φ i x) := by
  obtain ⟨hc, hm, hcomp, α, β, hα, hαβ, hb⟩ := h
  refine ⟨hc, fun i => (hm i).const_mul (u i), ?_, α, β, hα, hαβ, fun S c => ?_⟩
  · intro f hf horth
    refine hcomp f hf fun i => ?_
    have := horth i
    simp_rw [map_mul, mul_assoc] at this
    rw [integral_const_mul] at this
    have hu0 : conj (u i) ≠ 0 := by
      rw [map_ne_zero]
      intro h0
      have := hu i
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    exact (mul_eq_zero.1 this).resolve_left hu0
  · have := hb S (fun i => c i * u i)
    simp_rw [norm_mul, hu, mul_one, mul_assoc] at this
    exact this

theorem isRieszFamily_mul_unimodular_iff {φ : ι → X → ℂ} (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    IsRieszFamily μ (fun i x => u i * φ i x) ↔ IsRieszFamily μ φ := by
  refine ⟨fun h => ?_, fun h => h.mul_unimodular u hu⟩
  have h' := h.mul_unimodular (fun i => conj (u i)) (fun i => by rw [RCLike.norm_conj, hu])
  convert h' using 3 with i x
  rw [← mul_assoc, Complex.conj_mul', hu]
  simp

/-- Changing each function on a null set. -/
theorem IsRieszFamily.congr_ae {φ ψ : ι → X → ℂ} (h : IsRieszFamily μ φ)
    (hφψ : ∀ i, φ i =ᵐ[μ] ψ i) : IsRieszFamily μ ψ := by
  obtain ⟨hc, hm, hcomp, α, β, hα, hαβ, hb⟩ := h
  refine ⟨hc, fun i => (hm i).ae_eq (hφψ i), ?_, α, β, hα, hαβ, fun S c => ?_⟩
  · intro f hf horth
    refine hcomp f hf fun i => ?_
    rw [← horth i]
    apply integral_congr_ae
    filter_upwards [hφψ i] with x hx
    rw [hx]
  · have hall : ∀ᵐ x ∂μ, ∀ i, φ i x = ψ i x := ae_all_iff.2 hφψ
    have heq : ∫ x, ‖∑ i ∈ S, c i * φ i x‖ ^ 2 ∂μ = ∫ x, ‖∑ i ∈ S, c i * ψ i x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hall] with x hx
      simp only [hx]
    rw [← heq]
    exact hb S c

theorem IsRieszFamily.congr {φ ψ : ι → X → ℂ} (h : IsRieszFamily μ φ) (hφψ : φ = ψ) :
    IsRieszFamily μ ψ :=
  hφψ ▸ h

end Transfer

end RieszBases
