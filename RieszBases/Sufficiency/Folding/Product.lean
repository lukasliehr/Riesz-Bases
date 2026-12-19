module

public import RieszBases.Sufficiency.Folding.Bounds

@[expose] public section

/-!
# Nested product systems

The first variable of the ambient product is the base Y. The fibre X
can be either a circle or a finite set of sheets in a folding. The base
sets D i form a finite chain under inclusion. On the fibre over y we use
exactly the indices i with y ∈ D i.

The lower synthesis estimate removes the smallest base set first. On
that set every remaining index belongs to the fibre basis. Completeness
uses the opposite induction, starting with the largest base set.
-/

open MeasureTheory Set Finset Filter
open scoped ComplexConjugate

noncomputable section
namespace RieszBases.Folding

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {φ : I → X → ℂ} {ψ : I → J → Y → ℂ} {S : Set (Y × X)}
    {D : I → Set Y} {Γ : I → Set J}

def tensor (φ : I → X → ℂ) (ψ : I → J → Y → ℂ) (ij : I × J) (z : Y × X) : ℂ :=
  ψ ij.1 ij.2 z.1 * φ ij.1 z.2

def sectionAt (S : Set (Y × X)) (y : Y) := {x | (y,x) ∈ S}

theorem measurable_sectionAt (h : MeasurableSet S) (y : Y) :
    MeasurableSet (sectionAt S y) := h.preimage (measurable_const.prodMk measurable_id)

theorem integral_sections {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y × X → E} (hS : MeasurableSet S) (h : Integrable f (ν.prod μ)) :
    ∫ z in S, f z ∂ν.prod μ = ∫ y, ∫ x in sectionAt S y, f (y,x) ∂μ ∂ν := by
  rw [← integral_indicator hS, integral_prod _ (h.indicator hS)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [← integral_indicator (measurable_sectionAt hS y)]
  rfl

omit [IsFiniteMeasure ν] in
theorem integrable_sections {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y × X → E} (hS : MeasurableSet S) (h : Integrable f (ν.prod μ)) :
    Integrable (fun y => ∫ x in sectionAt S y, f (y,x) ∂μ) ν := by
  simp_rw [← integral_indicator (measurable_sectionAt hS _)]
  exact (h.indicator hS).integral_prod_left


theorem memLp_section {f : Y × X → ℂ} (h : MemLp f 2 (ν.prod μ)) :
    ∀ᵐ y ∂ν, MemLp (fun x => f (y,x)) 2 μ := by
  filter_upwards [h.aestronglyMeasurable.prodMk_left, (memLp_sq h).prod_right_ae]
    with y hm hi using (memLp_two_iff_integrable_sq_norm hm).mpr hi

theorem memLp_pair {f : Y × X → ℂ} (h : MemLp f 2 (ν.prod μ)) {g : X → ℂ}
    (hg : MemLp g 2 μ) :
    MemLp (fun y => ∫ x, conj (g x) * f (y,x) ∂μ) 2 ν := by
  have hm := (integrable_conj_mul (hg.comp_snd ν) h).integral_prod_left
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  refine ((memLp_sq h).integral_prod_left.const_mul (∫ x, ‖g x‖ ^ 2 ∂μ)).mono
    (hm.aestronglyMeasurable.norm.pow _ ) ?_
  filter_upwards [memLp_section h] with y hy
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
  apply le_trans _ (le_abs_self _)
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_integral_conj_mul_le hg hy) 2
  rwa [mul_pow, Real.sq_sqrt (integral_norm_sq_nonneg _),
    Real.sq_sqrt (integral_norm_sq_nonneg _)] at he

theorem ae_zero_of_sections {f : Y × X → ℂ} (h : MemLp f 2 (ν.prod μ))
    (hf : ∀ᵐ y ∂ν, (fun x => f (y,x)) =ᵐ[μ] 0) : f =ᵐ[ν.prod μ] 0 := by
  have hi := memLp_sq h
  have hz : ∫ z, ‖f z‖ ^ 2 ∂ν.prod μ = 0 := by
    rw [integral_prod _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with y hy
    apply integral_eq_zero_of_ae
    filter_upwards [hy] with x hx
    simp [show f (y,x) = 0 from hx]
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ =>
    sq_nonneg _) hi).mp hz
  filter_upwards [h0] with z h' using by simpa using h'


/-- Completeness of the product system, by reverse inclusion on base sets. -/
theorem tensor_complete [Countable I]
    (hS : MeasurableSet S) (hD : ∀ i, MeasurableSet (D i))
    (hfin : (Set.range D).Finite)
    (hchain : ∀ i j, D i ⊆ D j ∨ D j ⊆ D i)
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (ht : ∀ p, MemLp (tensor φ ψ p) 2 (ν.prod μ))
    (he : ∀ y, IsCompleteIn (μ.restrict (sectionAt S y))
      (fun i : {i | y ∈ D i} => φ i))
    (hb : ∀ i, IsCompleteIn (ν.restrict (D i)) (fun j : Γ i => ψ i j)) :
    IsCompleteIn ((ν.prod μ).restrict S)
      (fun p : {p : I × J | p.2 ∈ Γ p.1} => tensor φ ψ p) := by
  intro f hf ho
  let F := S.indicator f
  have hF : MemLp F 2 (ν.prod μ) :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hf
  let g := fun i y => ∫ x, conj (φ i x) * F (y,x) ∂μ
  have hgo (i : I) (j : Γ i) : ∫ y, conj (ψ i j y) * g i y ∂ν = 0 := by
    rw [← ho ⟨(i,j),j.property⟩, ← integral_indicator hS]
    have eq : S.indicator (fun z => conj (tensor φ ψ (i,j) z) * f z) =
        fun z => conj (tensor φ ψ (i,j) z) * F z := by
      ext z
      by_cases hz : z ∈ S <;> simp [F, hz]
    rw [eq, integral_prod _ (integrable_conj_mul (ht _) hF)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [tensor, map_mul, mul_assoc, g, integral_const_mul]
  have hzero (y : Y) (hy : MemLp (fun x => F (y,x)) 2 μ)
      (h : ∀ i, y ∈ D i → g i y = 0) : (fun x => F (y,x)) =ᵐ[μ] 0 := by
    have hz := he y (fun x => F (y,x)) (hy.restrict _) fun i => by
      rw [← integral_indicator (measurable_sectionAt hS y), ← h i i.property]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        by_cases hx : (y,x) ∈ S <;> simp [sectionAt, F, hx])
    rw [EventuallyEq, ae_restrict_iff' (measurable_sectionAt hS y)] at hz
    filter_upwards [hz] with x hx
    by_cases hxy : (y,x) ∈ S
    · exact hx hxy
    · simp [F, hxy]
  have hg (U : Set Y) (hU : U ∈ Set.range D) :
      ∀ i, D i = U → g i =ᵐ[ν] 0 := by
    refine (hfin.wellFoundedOn (r := (· > ·))).induction hU
      (P := fun U => ∀ i, D i = U → g i =ᵐ[ν] 0) ?_
    intro U _ ih
    ·
      intro i hi
      have hout : ∀ᵐ y ∂ν, y ∉ D i → (fun x => F (y,x)) =ᵐ[μ] 0 := by
        have hprev : ∀ᵐ y ∂ν, ∀ j, D j > U → g j y = 0 := by
          refine ae_all_iff.mpr fun j => ?_
          by_cases h : D j > U
          · filter_upwards [ih _ (Set.mem_range_self j) h j rfl] with y hy using fun _ => hy
          · exact Eventually.of_forall fun _ h' => (h h').elim
        filter_upwards [memLp_section hF, hprev] with y hy hprev
        intro hiy
        exact hzero y hy fun j hj => hprev j (by
          rw [← hi]
          exact lt_of_le_not_ge ((hchain i j).resolve_right (fun h => hiy (h hj)))
            (fun h => hiy (h hj)))
      have hz := hb i (g i) ((memLp_pair hF (hφ i)).restrict _) fun j => by
        rw [← integral_indicator (hD i), ← hgo i j]
        apply integral_congr_ae
        filter_upwards [hout] with y hy
        by_cases h : y ∈ D i
        · exact Set.indicator_of_mem h _
        · have : g i y = 0 := by
            apply integral_eq_zero_of_ae
            filter_upwards [hy h] with x hx
            simp [show F (y,x) = 0 from hx]
          simp [h, this]
      rw [EventuallyEq, ae_restrict_iff' (hD i)] at hz
      filter_upwards [hz, hout] with y hy hout
      by_cases h : y ∈ D i
      · exact hy h
      · apply integral_eq_zero_of_ae
        filter_upwards [hout h] with x hx
        simp [show F (y,x) = 0 from hx]
  have h0 := ae_zero_of_sections hF (by
    have hall : ∀ᵐ y ∂ν, ∀ i, g i y = 0 :=
      ae_all_iff.mpr fun i => hg _ (Set.mem_range_self i) i rfl
    filter_upwards [memLp_section hF, hall] with y hy hall
    exact hzero y hy (fun i _ => hall i))
  rw [EventuallyEq, ae_restrict_iff' hS]
  filter_upwards [h0] with z hz
  intro h
  simpa [F, h] using hz
