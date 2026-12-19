module

public import RieszBases.RieszFamily

@[expose] public section

/-!
# Rescaling the sheets of an integer fold

Use the half-open interval as a subtype so that all partition identities
hold pointwise. The product of its Lebesgue measure with counting
measure on the sheets pushes forward to a multiple of Lebesgue measure.
-/
open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section
namespace RieszBases.Folding

abbrev U := ↥(Set.Ico (0 : ℝ) 1)

def unitMeasure : Measure U := Measure.comap Subtype.val volume

instance standard_U : StandardBorelSpace U := measurableSet_Ico.standardBorel

variable {m : ℕ}

def sheet (l : Fin m) (t : U) : U :=
  ⟨((l.val : ℝ) + t.val) / m, by
    have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt l.isLt)
    have h : (l.val : ℝ) + 1 ≤ m := by exact_mod_cast l.isLt
    exact ⟨div_nonneg (add_nonneg (by positivity) t.property.1) hm.le,
      (div_lt_iff₀ hm).mpr (by linarith [t.property.2])⟩⟩

theorem sheet_val (l : Fin m) (t : U) :
    (sheet l t).val = ((l.val : ℝ) + t.val) / m := rfl

theorem sheet_mul (l : Fin m) (t : U) :
    (m : ℝ) * (sheet l t).val = (l.val : ℝ) + t.val := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt l.isLt)
  rw [sheet_val, mul_div_cancel₀ _ hm.ne']

theorem measurable_sheet : Measurable (fun z : U × Fin m => sheet z.2 z.1) := by
  have h : Measurable (fun j : Fin m => (j.val : ℝ)) := measurable_of_countable _
  exact ((h.comp measurable_snd).add
    (measurable_subtype_coe.comp measurable_fst) |>.div_const (m : ℝ)).subtype_mk

theorem sheet_index (l : Fin m) (t : U) : ⌊(m : ℝ) * (sheet l t).val⌋₊ = l.val := by
  rw [sheet_mul, Nat.floor_eq_iff (by linarith [t.property.1, Nat.cast_nonneg (α := ℝ) l.val])]
  exact ⟨le_add_of_nonneg_right t.property.1, add_lt_add_right t.property.2 _⟩

theorem sheet_eq_iff (l k : Fin m) (t u : U) :
    sheet l t = sheet k u ↔ l = k ∧ t = u := by
  constructor
  · intro h
    have hlk : l = k := Fin.ext (by rw [← sheet_index l t, h, sheet_index])
    subst k
    exact ⟨rfl, Subtype.ext (add_left_cancel (by
      rw [← sheet_mul l t, h, sheet_mul] : (l.val : ℝ) + t.val = (l.val : ℝ) + u.val))⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem exists_sheet [NeZero m] (x : U) : ∃ (l : Fin m) (t : U), sheet l t = x := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h0 := mul_nonneg hm.le x.property.1
  let k := ⌊(m : ℝ) * x.val⌋₊
  have hk : k < m := (Nat.floor_lt h0).mpr (by nlinarith [x.property.2])
  let t : U := ⟨m * x.val - k, sub_nonneg.mpr (Nat.floor_le h0),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
  refine ⟨⟨k,hk⟩, t, Subtype.ext ?_⟩
  apply mul_left_cancel₀ hm.ne'
  rw [sheet_mul]
  exact add_sub_cancel _ _


theorem val_map : unitMeasure.map (fun t => t.val) =
    volume.restrict (Ico (0 : ℝ) 1) :=
  map_comap_subtype_coe measurableSet_Ico _

instance finite_volume_U : IsFiniteMeasure unitMeasure := by
  constructor
  have he := congrArg (fun μ : Measure ℝ => μ Set.univ) val_map
  simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at he
  rw [he, Real.volume_Ico]
  exact ENNReal.ofReal_lt_top

theorem affine_map {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (volume : Measure ℝ).map (fun t => (b + t) / a) = ENNReal.ofReal a • volume := by
  have he : (fun t : ℝ => (b + t) / a) =
      (fun x : ℝ => a⁻¹ • x) ∘ (fun t => b + t) := by
    funext t
    simp [div_eq_mul_inv, mul_comm]
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), map_add_left_eq_self,
    Measure.map_addHaar_smul volume (inv_ne_zero ha.ne')]
  simp [abs_of_pos ha]

theorem map_sheet (l : Fin m) :
    unitMeasure.map (sheet l) =
      ((m : ℝ≥0∞) • unitMeasure).restrict (Set.range (sheet l)) := by
  let v : U → ℝ := Subtype.val
  let f := fun t : ℝ => (l.val + t) / (m : ℝ)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt l.isLt
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe measurableSet_Ico
  have he : MeasurableEmbedding f :=
    (show Measurable f by unfold f; fun_prop).measurableEmbedding
      (fun x y h => add_left_cancel ((div_left_inj' hm.ne').mp h))
  have hs : Measurable (sheet l) :=
    measurable_sheet.comp (measurable_id.prodMk measurable_const)
  have eh : v ∘ sheet l = f ∘ v := rfl
  have e : v ⁻¹' (f '' Ico (0 : ℝ) 1) = Set.range (sheet l) := by
    ext x
    exact ⟨by rintro ⟨t,ht,htx⟩; exact ⟨⟨t,ht⟩,Subtype.ext htx⟩,
      by rintro ⟨t,rfl⟩; exact ⟨_,t.property,rfl⟩⟩
  apply hv.map_injective
  rw [Measure.map_map hv.measurable hs, eh, ← Measure.map_map he.measurable hv.measurable,
    show unitMeasure.map v = _ from val_map, ← e, ← hv.restrict_map,
    Measure.map_smul _ hv.measurable.aemeasurable, show unitMeasure.map v = _ from val_map]
  have sub : f '' Ico (0 : ℝ) 1 ⊆ Ico (0 : ℝ) 1 := by
    rintro _ ⟨t,ht,rfl⟩
    exact (sheet l ⟨t,ht⟩).property
  have em : (volume : Measure ℝ).map f = (m : ℝ≥0∞) • volume := by
    simpa [f] using affine_map hm l.val
  have h := he.restrict_map volume (f '' Ico (0 : ℝ) 1)
  rw [em, Set.preimage_image_eq _ he.injective] at h
  rw [← h, ← Measure.restrict_smul, Measure.restrict_restrict'
    measurableSet_Ico, Set.inter_eq_self_of_subset_left sub]


variable {Y : Type*} [MeasurableSpace Y]

def unfoldSheet (z : (U × Y) × Fin m) : U × Y := (sheet z.2 z.1.1, z.1.2)

theorem measurable_unfoldSheet : Measurable (unfoldSheet (Y := Y) (m := m)) :=
  (measurable_sheet.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

omit [MeasurableSpace Y] in
theorem injective_unfoldSheet : Function.Injective (unfoldSheet (Y := Y) (m := m)) := by
  rintro ⟨⟨t,y⟩,l⟩ ⟨⟨u,z⟩,k⟩ h
  obtain ⟨rfl,rfl⟩ := (sheet_eq_iff l k t u).mp (congrArg Prod.fst h)
  have : y = z := congrArg Prod.snd h
  rw [this]

theorem map_unfoldSheet [NeZero m] (ν : Measure Y) [IsFiniteMeasure ν] :
    ((unitMeasure.prod ν).prod Measure.count).map (unfoldSheet (m := m)) =
      (m : ℝ≥0∞) • unitMeasure.prod ν := by
  let R := fun l : Fin m => Set.range (sheet l) ×ˢ (Set.univ : Set Y)
  have hd : Pairwise (Function.onFun Disjoint R) := by
    intro l k hlk
    apply Set.disjoint_left.mpr
    rintro ⟨t,y⟩ ⟨⟨u,hu⟩,_⟩ ⟨⟨v,hv⟩,_⟩
    exact hlk ((sheet_eq_iff l k u v).mp (hu.trans hv.symm)).1
  have hr : (⋃ l, R l) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨t,y⟩
    obtain ⟨l,u,hu⟩ := exists_sheet (m := m) t
    exact Set.mem_iUnion.mpr ⟨l,⟨u,hu⟩,Set.mem_univ _⟩
  have hs (l : Fin m) : Measurable (sheet l) :=
    measurable_sheet.comp (measurable_id.prodMk measurable_const)
  have hm (l : Fin m) : MeasurableSet (R l) := by
    have he := (hs l).measurableEmbedding (fun t u h => ((sheet_eq_iff l l t u).mp h).2)
    exact he.measurableSet_range.prod MeasurableSet.univ
  have hu : Measurable (unfoldSheet (m := m) (Y := Y)) := measurable_unfoldSheet
  unfold Measure.count
  rw [Measure.prod_sum_right, Measure.map_sum hu.aemeasurable]
  conv_rhs => rw [← Measure.restrict_univ (μ := (m : ℝ≥0∞) • unitMeasure.prod ν), ← hr, Measure.restrict_iUnion hd hm]
  apply congrArg Measure.sum
  funext l
  rw [Measure.prod_dirac, Measure.map_map hu measurable_prodMk_right]
  change (unitMeasure.prod ν).map (Prod.map (sheet l) id) = _
  rw [← Measure.map_prod_map _ _ (hs l) measurable_id, Measure.map_id, map_sheet,
    Measure.restrict_prod_eq_prod_univ, Measure.prod_smul_left]

end RieszBases.Folding
