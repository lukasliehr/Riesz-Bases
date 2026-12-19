module

public import RieszBases.Sufficiency.Folding.Lower
public import RieszBases.Sufficiency.Folding.Phase
public import RieszBases.Sufficiency.Folding.Vandermonde

@[expose] public section

/-!
# Folding in one coordinate

Given bases on all superlevels of the sheet count, translate those
bases into consecutive residue classes and combine.
-/
open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate

noncomputable section
namespace RieszBases.Folding

section Abstract

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem memLp_modulate {u : X → ℂ} (hm : Measurable u) (hu : ∀ x, ‖u x‖ = 1)
    {f : X → ℂ} (hf : MemLp f 2 μ) : MemLp (fun x => u x * f x) 2 μ :=
  hf.norm.mono' (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp [hu])

theorem modulate {φ : I → X → ℂ} (h : IsRieszFamily μ φ) {u : X → ℂ}
    (hm : Measurable u) (hu : ∀ x, ‖u x‖ = 1) :
    IsRieszFamily μ (fun i x => u x * φ i x) := by
  obtain ⟨A,B,hA,hAB,hb⟩ := h.bounds
  refine ⟨h.countable, fun i => memLp_modulate hm hu (h.memLp i), ?_,
    A,B,hA,hAB,fun s a => ?_⟩
  · intro f hf ho
    have hg := memLp_modulate (show Measurable (fun x => conj (u x)) by fun_prop) (fun x => by simp [hu]) hf
    have hz := h.complete _ hg fun i => by
      rw [← ho i]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [map_mul]; ring
    filter_upwards [hz] with x hx
    have hn : conj (u x) ≠ 0 := by
      rw [map_ne_zero]
      exact norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    exact (mul_eq_zero.mp hx).resolve_left hn
  · have he (x : X) :
        ∑ i ∈ s, a i * (u x * φ i x) = u x * ∑ i ∈ s, a i * φ i x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [he, norm_mul, hu, one_mul]
    exact hb s a

theorem on_image {f : J → X → ℂ} {g : I → J} (hg : Function.Injective g)
    {s : Set I} (h : IsRieszFamily μ (fun i : s => f (g i))) :
    IsRieszFamily μ (fun j : g '' s => f j) := by
  let e := Equiv.Set.image g s hg
  apply (h.comp_equiv e.symm).congr
  funext j
  exact congrArg f (congrArg Subtype.val (e.apply_symm_apply j))

theorem transfer {T : X → Y} {c : ℝ≥0∞} (he : MeasurableEmbedding T)
    (hm : μ.map T = c • ν) (hc : c ≠ 0) (ht : c ≠ ⊤)
    (S : Set Y) (φ : I → Y → ℂ) :
    IsRieszFamily (ν.restrict S) φ ↔
      IsRieszFamily (μ.restrict (T ⁻¹' S)) (fun i => φ i ∘ T) := by
  rw [← isRieszFamily_smul_measure_iff hc ht, ← Measure.restrict_smul, ← hm,
    he.restrict_map, isRieszFamily_map_iff he]

end Abstract


universe v
variable {m : ℕ} {Y : Type*} {K : Type v} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {f : K → Y → ℂ}

def active (S : Set (U × Y)) (y : U × Y) : Set (Fin m) :=
  {l | unfoldSheet (y,l) ∈ S}

def level (S : Set (U × Y)) (j : Fin m) : Set (U × Y) :=
  {y | j.val < (active (m := m) S y).ncard}

omit [MeasurableSpace Y] in
theorem level_mono {S T : Set (U × Y)} (h : S ⊆ T) (j : Fin m) :
    level S j ⊆ level T j := fun y hy =>
  lt_of_lt_of_le hy (Set.ncard_le_ncard (show active (m := m) S y ⊆ active T y
    from fun _ hx => h hx))

theorem measurable_level {S : Set (U × Y)} (h : MeasurableSet S) (j : Fin m) :
    MeasurableSet (level S j) := by
  classical
  have hm (l : Fin m) : MeasurableSet {y | l ∈ active S y} :=
    h.preimage (measurable_unfoldSheet.comp (measurable_id.prodMk measurable_const))
  have hcard : Measurable fun y => (active (m := m) S y).ncard := by
    have he (y : U × Y) : (active (m := m) S y).ncard =
        ∑ l : Fin m, if l ∈ active S y then 1 else 0 := by
      rw [← Finset.card_filter]
      have hset : Finset.univ.filter (fun l : Fin m => l ∈ active S y) =
          (active S y).toFinset := by ext; simp
      rw [hset, Set.toFinset_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simp_rw [he]
    exact Finset.measurable_fun_sum _ fun l _ =>
      Measurable.ite (hm l) measurable_const measurable_const
  exact measurableSet_lt measurable_const hcard

def merge [NeZero m] (Γ : Fin m → Set (ℤ × K)) : Set (ℤ × K) :=
  assemble '' {p : Fin m × (ℤ × K) | p.2 ∈ Γ p.1}

theorem merge_mono [NeZero m] {Γ Δ : Fin m → Set (ℤ × K)}
    (h : ∀ j, Γ j ⊆ Δ j) : merge Γ ⊆ merge Δ :=
  Set.image_mono fun p hp => h p.1 hp

def sheetPower (j l : Fin m) : ℂ := root l ^ j.val

theorem full_sheet [StandardBorelSpace Y] [NeZero m]
    (hfull : IsRieszFamily (unitMeasure.prod ν) (axis f)) :
    IsRieszFamily ((unitMeasure.prod ν).prod Measure.count)
      (tensor (sheetPower (m := m)) (modulated f)) := by
  let T := unfoldSheet (Y := Y) (m := m)
  let φ := fun (j l : Fin m) => root l ^ j.val
  have hm : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne m
  have he : MeasurableEmbedding T :=
    measurable_unfoldSheet.measurableEmbedding injective_unfoldSheet
  have tr {I : Type v} (A : Set (U × Y)) (g : I → U × Y → ℂ) :=
    transfer he (map_unfoldSheet (m := m) ν) hm (ENNReal.natCast_ne_top _) A g
  have ht : IsRieszFamily ((unitMeasure.prod ν).prod Measure.count)
      (tensor φ (modulated f)) := by
    have hh := (tr Set.univ (fun p => axis f (assemble (m := m) p))).mp
      (by rw [Measure.restrict_univ]; exact hfull.comp_equiv (assemble (m := m)))
    rw [Set.preimage_univ, Measure.restrict_univ] at hh
    exact hh.congr (by funext p z; exact axis_sheet f p z)
  exact ht

theorem fold_lift [Countable K] [StandardBorelSpace Y] [NeZero m]
    (hfull : IsRieszFamily (unitMeasure.prod ν) (axis f))
    {S : Set (U × Y)} (hS : MeasurableSet S)
    {Γ : Fin m → Set (ℤ × K)}
    (h : ∀ j, IsRieszFamily ((unitMeasure.prod ν).restrict (level S j))
      (fun p : Γ j => axis f p)) :
    IsRieszFamily (((unitMeasure.prod ν).prod Measure.count).restrict
        (unfoldSheet ⁻¹' S))
      (fun p : {p : Fin m × (ℤ × K) | p.2 ∈ Γ p.1} =>
        tensor (sheetPower (m := m)) (modulated f) p.val) := by
  let T := unfoldSheet (Y := Y) (m := m)
  let φ := fun (j l : Fin m) => root l ^ j.val
  let W := T ⁻¹' S
  have ht := full_sheet (m := m) hfull
  have hφ (j : Fin m) : MemLp (φ j) 2 Measure.count := by
    exact (memLp_two_iff_integrable_sq_norm
      (measurable_of_countable _).aestronglyMeasurable).mpr
      (integrable_count_iff.mpr (hasSum_fintype _).summable)
  have hψ (j : Fin m) (p : ℤ × K) :
      MemLp (modulated f j p) 2 (unitMeasure.prod ν) :=
    memLp_modulate ((measurable_modulator j).comp measurable_fst)
      (fun _ => osc_norm _) (hfull.memLp p)
  have hb (j : Fin m) : IsRieszFamily ((unitMeasure.prod ν).restrict (level S j))
      (fun p : Γ j => modulated f j p) :=
    modulate (h j) ((measurable_modulator j).comp measurable_fst) (fun _ => osc_norm _)
  have hc (i j : Fin m) : level S i ⊆ level S j ∨ level S j ⊆ level S i := by
    rcases le_total j.val i.val with h | h
    · exact Or.inl fun _ hx => lt_of_le_of_lt h hx
    · exact Or.inr fun _ hx => lt_of_le_of_lt h hx
  have hk (y : U × Y) : IsRieszFamily (Measure.count.restrict (sectionAt W y))
      (fun j : {j : Fin m | y ∈ level S j} => φ j) :=
    finite_subbasis root root_injective (active S y)
  have hfib : (Set.range (fun y => (sectionAt W y, {i : Fin m | y ∈ level S i}))).Finite :=
    Set.toFinite _
  have H := tensor_basis (hS.preimage (measurable_unfoldSheet (m := m))) (fun i => measurable_level hS i)
    hc hφ hψ ht hk hb (Set.finite_range _) hfib
  exact H

theorem fold_basis [Countable K] [StandardBorelSpace Y] [NeZero m]
    (hfull : IsRieszFamily (unitMeasure.prod ν) (axis f))
    {S : Set (U × Y)} (hS : MeasurableSet S)
    {Γ : Fin m → Set (ℤ × K)}
    (h : ∀ j, IsRieszFamily ((unitMeasure.prod ν).restrict (level S j))
      (fun p : Γ j => axis f p)) :
    IsRieszFamily ((unitMeasure.prod ν).restrict S) (fun p : merge Γ => axis f p) := by
  let T := unfoldSheet (Y := Y) (m := m)
  have hm : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne m
  have he : MeasurableEmbedding T :=
    measurable_unfoldSheet.measurableEmbedding injective_unfoldSheet
  have tr {I : Type v} (A : Set (U × Y)) (g : I → U × Y → ℂ) :=
    transfer he (map_unfoldSheet (m := m) ν) hm (ENNReal.natCast_ne_top _) A g
  have H := fold_lift hfull hS h
  apply on_image (assemble (m := m) (K := K)).injective
  apply (tr S (fun p : {p : Fin m × (ℤ × K) | p.2 ∈ Γ p.1} => axis f (assemble (m := m) p.val))).mpr
  exact H.congr (by funext p z; exact (axis_sheet f p.val z).symm)

end RieszBases.Folding
