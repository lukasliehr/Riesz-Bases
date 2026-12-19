module

public import RieszBases.Sufficiency.Folding.Short
public import RieszBases.Sufficiency.Folding.Jumps

@[expose] public section

/-!
# Half-open arcs and their rotations
-/
open Set MeasureTheory

noncomputable section
namespace RieszBases.Folding

def shift (a : U) (x : U) : U :=
  ⟨Int.fract (x.val - a.val),Int.fract_nonneg _,Int.fract_lt_one _⟩

private def circle (x : U) : UnitAddCircle := x.val

private theorem circle_embed : MeasurableEmbedding circle := by
  refine ((AddCircle.measurePreserving_mk 1 0).measurable.comp
    (measurable_subtype_coe (p := (· ∈ Ico (0 : ℝ) 1)))).measurableEmbedding ?_
  intro x y he
  exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by simp) (by simp)).mp he)

private theorem circle_map : unitMeasure.map circle = volume := by
  have h := (AddCircle.measurePreserving_mk 1 0).map_eq
  rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  change unitMeasure.map (((↑) : ℝ → UnitAddCircle) ∘ Subtype.val) = _
  rw [← Measure.map_map (AddCircle.measurePreserving_mk 1 0).measurable
    measurable_subtype_coe, val_map, Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact h

theorem measurable_shift (a : U) : Measurable (shift a) :=
  (measurable_subtype_coe.sub_const a.val).fract.subtype_mk

private theorem circle_shift (a x : U) :
    circle (shift a x) = circle x + -circle a := by
  simp [circle,shift,sub_eq_add_neg]

theorem shift_embed (a : U) : MeasurableEmbedding (shift a) := by
  refine (measurable_shift a).measurableEmbedding fun x y h => circle_embed.injective ?_
  apply add_right_cancel (b := -circle a)
  rw [← circle_shift, ← circle_shift, h]

theorem shift_map (a : U) : unitMeasure.map (shift a) = unitMeasure := by
  apply circle_embed.map_injective
  rw [Measure.map_map circle_embed.measurable (measurable_shift a),
    show circle ∘ shift a = (fun z => z + -circle a) ∘ circle from funext (circle_shift a),
    ← Measure.map_map (measurable_add_const _) circle_embed.measurable, circle_map,
    map_add_right_eq_self]

theorem shift_tone (a : U) (n : ℤ) (x : U) :
    tone n (shift a x) = osc (n * -a.val) * tone n x := by
  let k := ⌊x.val - a.val⌋
  have h : (shift a x).val = (x.val - a.val) - k := rfl
  unfold tone
  rw [h, show (n : ℝ) * (x.val - a.val - (k : ℝ)) =
    (n : ℝ) * -a.val + n * x.val + ((-(n*k) : ℤ) : ℝ) by push_cast; ring,
    osc_add, osc_int, mul_one, osc_add]

theorem shift_basis (a : U) {Γ : Set ℤ} {S : Set U} (h : LineBasis S Γ) :
    LineBasis (shift a ⁻¹' S) Γ := by
  have hh := h
  unfold LineBasis at hh
  conv at hh => lhs; lhs; rw [← shift_map a]
  rw [(shift_embed a).restrict_map, isRieszFamily_map_iff (shift_embed a)] at hh
  simp only [Function.comp_def,shift_tone] at hh
  exact (isRieszFamily_mul_unimodular_iff _ (fun _ => osc_norm _)).mp hh

theorem start_measure {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    unitMeasure.real (start a) = a := by
  have he : unitMeasure (start a) = volume (Ico (0 : ℝ) a) := by
    have hm := MeasurableEmbedding.subtype_coe (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
    have h := hm.map_apply unitMeasure (Subtype.val '' start a)
    rw [Set.preimage_image_eq _ hm.injective, val_map, image_start hb,
      Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_self_of_subset_left (Set.Ico_subset_Ico le_rfl hb)] at h
    exact h.symm
  rw [Measure.real,he,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal ha]

def IsArc (S : Set U) : Prop :=
  ∃ (a : U) (b : ℝ), 0 ≤ b ∧ b ≤ 1 ∧ S = shift a ⁻¹' start b

theorem IsArc.basis {S : Set U} (h : IsArc S) {Γ : Set ℤ}
    (hb : LineBasis (start (unitMeasure.real S)) Γ) : LineBasis S Γ := by
  obtain ⟨a,b,h₁,h₂,rfl⟩ := h
  have he : unitMeasure.real (shift a ⁻¹' start b) = b := by
    unfold Measure.real
    rw [← (shift_embed a).map_apply, shift_map]
    exact start_measure h₁ h₂
  rw [he] at hb
  exact shift_basis a hb


theorem shift_val (a x : U) : (shift a x).val =
    x.val - a.val + if a ≤ x then 0 else 1 := by
  change Int.fract (x.val - a.val) = _
  by_cases h : a ≤ x
  · rw [ite_eq_left h,add_zero,Int.fract_eq_self]
    exact ⟨sub_nonneg.mpr h,by linarith [x.property.2,a.property.1]⟩
  · have h' : x.val < a.val := not_le.mp h
    rw [ite_eq_right h]
    conv_lhs => rw [← Int.fract_add_one]
    rw [Int.fract_eq_self]
    constructor <;> linarith [a.property.2,x.property.1]

theorem shift_lt (a b t : U) : (shift a t).val < (shift a b).val ↔
    (bit (¬a ≤ b) + (bit (a ≤ t) - bit (b ≤ t)) = 1) := by
  rw [shift_val,shift_val]
  unfold bit
  have ha := a.property
  have hb := b.property
  have ht := t.property
  simp only [Set.mem_Ico] at ha hb ht
  have h₁ : a ≤ t ↔ a.val ≤ t.val := Iff.rfl
  have h₂ : b ≤ t ↔ b.val ≤ t.val := Iff.rfl
  have h₃ : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
  simp only [h₁,h₂,h₃]
  split_ifs <;> constructor <;> intro h <;> first | omega | linarith

end RieszBases.Folding
