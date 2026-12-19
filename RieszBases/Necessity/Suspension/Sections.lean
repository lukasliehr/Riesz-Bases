import RieszBases.RieszFamily
import RieszBases.Spectral.Calculus

/-!
# Fubini as a Hilbert space equivalence

Sections are strongly measurable by the distance criterion. This realization
also identifies representatives on almost every slice of the product.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

private theorem strongOfDist {α E : Type*} [MeasurableSpace α] [MetricSpace E]
    [SecondCountableTopology E] (f : α → E)
    (h : ∀ y, Measurable fun x => dist (f x) y) : StronglyMeasurable f := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  refine measurable_of_isOpen fun U hU => ?_
  choose r hr he using fun x : U => Metric.isOpen_iff.1 hU x x.2
  obtain ⟨D,hD,heq⟩ := eq_open_union_countable (fun x : U => Metric.ball x.val (r x))
    (fun _ => Metric.isOpen_ball)
  have hc : (⋃ x : U, Metric.ball x.val (r x)) = U :=
    Subset.antisymm (iUnion_subset he) fun x hx =>
      mem_iUnion.2 ⟨⟨x,hx⟩, Metric.mem_ball_self (hr _)⟩
  rw [hc] at heq
  rw [← heq, preimage_iUnion₂]
  exact MeasurableSet.biUnion hD fun x _ => measurableSet_lt (h x.val) measurable_const

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

open Classical in
private def sectionVal (f : Lp ℂ 2 (μ.prod ν)) (s : α) : Lp ℂ 2 ν :=
  if h : MemLp (fun x => f (s,x)) 2 ν then h.toLp _ else 0

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem sectionVal_mem_iff (f : Lp ℂ 2 (μ.prod ν)) (s : α) :
    MemLp (fun x => f (s,x)) 2 ν ↔ Integrable (fun x => ‖f (s,x)‖ ^ 2) ν :=
  memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable f).comp_measurable measurable_prodMk_left).aestronglyMeasurable

private theorem sectionVal_ae (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ s ∂μ, (sectionVal f s : β → ℂ) =ᵐ[ν] fun x => f (s,x) := by
  filter_upwards [(integrable_norm_sq_Lp f).prod_right_ae] with s hs
  have hm := (sectionVal_mem_iff f s).2 hs
  rw [sectionVal, dite_eq_left hm]
  exact hm.coeFn_toLp

variable [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]

omit [IsFiniteMeasure μ] in
private theorem sectionVal_sm (f : Lp ℂ 2 (μ.prod ν)) : StronglyMeasurable (sectionVal f) := by
  classical
  refine strongOfDist _ fun y => ?_
  let U := {s | MemLp (fun x => f (s,x)) 2 ν}
  have hm : MeasurableSet U := by
    simp only [U, sectionVal_mem_iff]
    exact measurableSet_integrable
      (f := fun s x => ‖f (s,x)‖ ^ 2) ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).stronglyMeasurable
  let g (s : α) := Real.sqrt (∫ x, ‖f (s,x) - y x‖ ^ 2 ∂ν)
  have hg : Measurable g := by
    have hs : StronglyMeasurable fun p : α × β => ‖f p - y p.2‖ ^ 2 :=
      (((Lp.stronglyMeasurable f).measurable.sub
        ((Lp.stronglyMeasurable y).measurable.comp measurable_snd)).norm.pow_const 2).stronglyMeasurable
    exact hs.integral_prod_right'.measurable.sqrt
  have he : (fun s => dist (sectionVal f s) y) = U.piecewise g (fun _ => ‖y‖) := by
    funext s
    by_cases h : s ∈ U
    · rw [piecewise_eq_of_mem _ _ _ h, dist_eq_norm]
      unfold g
      rw [← Real.sqrt_sq (norm_nonneg (sectionVal f s - y)), L2_norm_sq_eq_integral]
      refine congrArg Real.sqrt (integral_congr_ae ?_)
      have h' : MemLp (fun x => f (s,x)) 2 ν := h
      rw [sectionVal, dite_eq_left h']
      filter_upwards [Lp.coeFn_sub (h'.toLp _) y, h'.coeFn_toLp] with x h₁ h₂
      rw [h₁, Pi.sub_apply, h₂]
    · have h' : ¬ MemLp (fun x => f (s,x)) 2 ν := h
      rw [piecewise_eq_of_notMem _ _ _ h, sectionVal, dite_eq_right h', dist_zero_left]
  rw [he]
  exact hg.piecewise hm measurable_const

private theorem sectionVal_mem (f : Lp ℂ 2 (μ.prod ν)) : MemLp (sectionVal f) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (sectionVal_sm f).aestronglyMeasurable]
  refine (integrable_norm_sq_Lp f).integral_prod_left.congr ?_
  filter_upwards [sectionVal_ae f] with s hs
  rw [L2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  rw [hx]

private def curryVal (f : Lp ℂ 2 (μ.prod ν)) : Lp (Lp ℂ 2 ν) 2 μ :=
  (sectionVal_mem f).toLp _

private theorem curryVal_ae (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ s ∂μ, (curryVal f s : β → ℂ) =ᵐ[ν] fun x => f (s,x) := by
  filter_upwards [(sectionVal_mem f).coeFn_toLp, sectionVal_ae f] with s h₁ h₂
  rw [curryVal, h₁]
  exact h₂

private theorem curryVal_inner (f g : Lp ℂ 2 (μ.prod ν)) :
    ⟪curryVal f,curryVal g⟫_ℂ = ⟪f,g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, integral_prod _ (L2.integrable_inner f g)]
  refine integral_congr_ae ?_
  filter_upwards [curryVal_ae f, curryVal_ae g] with s hs ht
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hs,ht] with x h₁ h₂
  rw [h₁,h₂]

private def curryIso (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] :
    Lp ℂ 2 (μ.prod ν) →ₗᵢ[ℂ] Lp (Lp ℂ 2 ν) 2 μ where
  toFun := curryVal
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [curryVal_ae f, curryVal_ae g, curryVal_ae (f+g),
      Lp.coeFn_add (curryVal f) (curryVal g), Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g)]
      with s hs ht hu hv hw
    rw [hv, Pi.add_apply]
    refine Lp.ext ?_
    filter_upwards [hs,ht,hu,hw,Lp.coeFn_add (curryVal f s) (curryVal g s)] with x a b c d e
    rw [e, Pi.add_apply, c, d, Pi.add_apply, a, b]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [curryVal_ae f, curryVal_ae (c • f), Lp.coeFn_smul c (curryVal f),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c f)] with s hs ht hu hv
    rw [RingHom.id_apply, hu, Pi.smul_apply]
    refine Lp.ext ?_
    filter_upwards [hs,ht,hv,Lp.coeFn_smul c (curryVal f s)] with x a b d e
    rw [e, Pi.smul_apply, b, d, Pi.smul_apply, a]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (curryVal x)).trans
      ((congrArg RCLike.re (curryVal_inner x x)).trans (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm)

private theorem curryIso_surjective : Function.Surjective (curryIso μ ν) := by
  let T := curryIso μ ν
  refine Lp.induction (by norm_num) (fun g => g ∈ range T) ?_ ?_ T.isometry.isClosedEmbedding.isClosed_range
  · intro y U hU hμU
    let f := (Prod.fst ⁻¹' U : Set (α × β)).indicator fun p => y p.2
    have hf : MemLp f 2 (μ.prod ν) := ((Lp.memLp y).comp_snd μ).indicator (measurable_fst hU).nullMeasurableSet
    refine ⟨hf.toLp f, Lp.ext ?_⟩
    rw [Lp.simpleFunc.coe_indicatorConst]
    filter_upwards [curryVal_ae (hf.toLp f), Measure.ae_ae_of_ae_prod hf.coeFn_toLp,
      indicatorConstLp_coeFn (p := 2) (hs := hU) (hμs := hμU.ne) (c := y)] with s hs ht hu
    change curryVal (hf.toLp f) s = _
    rw [hu]
    refine Lp.ext ?_
    filter_upwards [hs,ht,Lp.coeFn_zero ℂ 2 ν] with x a b c
    rw [a,b]
    by_cases h : s ∈ U
    · simp [f,h]
    · simp [f,h]
      exact c.symm
  · rintro f g hf hg _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, by rw [map_add,ha,hb]⟩

/-- Fubini unitary, with the original representatives retained on a.e. slice. -/
def curryL2 (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] :
    Lp ℂ 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp (Lp ℂ 2 ν) 2 μ :=
  LinearIsometryEquiv.ofSurjective (curryIso μ ν) curryIso_surjective

theorem coeFn_curryL2 (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ s ∂μ, (curryL2 μ ν f s : β → ℂ) =ᵐ[ν] fun x => f (s,x) :=
  curryVal_ae f

end RieszBases.Suspension
