module

public import RieszBases.Sufficiency.Folding.Fold
public import RieszBases.Box

@[expose] public section

/-!
# Short intervals and integer frequencies

Perturb the unit interval basis in normalized coordinates. For lengths
at most a tenth the nearest integer error after rescaling is at most
one twentieth.
-/

open Set MeasureTheory Filter
open scoped ENNReal Real

noncomputable section
namespace RieszBases.Folding

def start (a : ℝ) : Set U := {x | x.val < a}

theorem measurable_start (a : ℝ) : MeasurableSet (start a) :=
  measurable_subtype_coe measurableSet_Iio

abbrev LineBasis (S : Set U) (Γ : Set ℤ) :=
  IsRieszFamily (unitMeasure.restrict S) (fun n : Γ => tone n)

local notation "E₁" => EuclideanSpace ℝ (Fin 1)

def coordEquiv : E₁ ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))

theorem coordEquiv_apply (x : E₁) : coordEquiv x = x 0 := rfl

theorem coord_preserving :
    MeasurePreserving coordEquiv volume volume :=
  (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).comp
    (PiLp.volume_preserving_ofLp (Fin 1))

theorem coord_cube : (volume.restrict (unitCube 1)).map coordEquiv =
    volume.restrict (Ico (0 : ℝ) 1) := by
  have he : unitCube 1 = coordEquiv ⁻¹' (Icc 0 1) := by
    ext x; simp [unitCube, Fin.forall_fin_one, coordEquiv_apply]
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc, he, ← coordEquiv.restrict_map,
    coord_preserving.map_eq]

theorem osc_coord (ξ x : E₁) : e ξ x = osc (ξ 0 * coordEquiv x) := by
  simp [osc,e,coordEquiv_apply,PiLp.inner_apply]
  congr 1
  ring

theorem unit_osc_series {I : Type*} (ξ : I → E₁)
    (h : IsRieszFamily (volume.restrict (unitCube 1)) (fun i => e (ξ i))) :
    IsRieszFamily unitMeasure (fun i t => osc (ξ i 0 * t.val)) := by
  let f := fun i x => osc (ξ i 0 * x)
  have he : IsRieszFamily ((volume.restrict (unitCube 1)).map coordEquiv) f :=
    (isRieszFamily_map_iff coordEquiv.measurableEmbedding f).mpr
      (h.congr (by funext i x; exact osc_coord _ _))
  rw [coord_cube, ← val_map,
    isRieszFamily_map_iff (MeasurableEmbedding.subtype_coe measurableSet_Ico)] at he
  exact he

def vecOne (b : ℝ) : E₁ := WithLp.toLp 2 (fun _ => b)

theorem vecOne_cube :
    IsRieszFamily (volume.restrict (unitCube 1)) (fun i : ℤ => e (vecOne i)) :=
  isRieszFamily_unitCube.comp_equiv (Equiv.piUnique (fun _ : Fin 1 => ℤ)).symm

theorem tone_full : IsRieszFamily unitMeasure tone :=
  unit_osc_series (fun i : ℤ => vecOne i) vecOne_cube

theorem unit_full : LineBasis Set.univ Set.univ := by
  unfold LineBasis
  rw [Measure.restrict_univ]
  exact tone_full.comp_equiv (Equiv.Set.univ ℤ)

theorem unit_empty : LineBasis ∅ ∅ := by
  unfold LineBasis
  rw [Measure.restrict_empty]
  exact ⟨inferInstance, by simp, fun f _ _ => by simp [EventuallyEq], 1,1,one_pos,le_rfl,
    fun s c => by simp [Subsingleton.elim s ∅]⟩

theorem small_error {a : ℝ} (ha : 0 < a) (n : ℤ) :
    |a * (round ((n : ℝ) / a) : ℝ) - n| ≤ a / 2 := by
  have h := mul_le_mul_of_nonneg_left (abs_sub_round ((n : ℝ) / a)) ha.le
  nth_rw 1 [← abs_of_pos ha] at h
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ ha.ne', abs_sub_comm] at h
  linarith

theorem short_perturb {a : ℝ} (ha : 0 < a) (hb : a ≤ 1 / 10) :
    IsRieszFamily unitMeasure
      (fun n : ℤ => fun t => osc ((a * (round ((n : ℝ) / a) : ℝ)) * t.val)) ∧
    Function.Injective (fun n : ℤ => round ((n : ℝ) / a)) := by
  let μ := volume.restrict (unitCube 1)
  have : IsFiniteMeasure μ := by
    constructor
    have he := congrArg (fun ν : Measure ℝ => ν Set.univ) coord_cube
    simp only [Measure.map_apply coordEquiv.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at he
    unfold μ
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, he, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  let ξ := fun i : ℤ => vecOne i
  let ζ := fun i : ℤ => vecOne (a * (round ((i : ℝ) / a) : ℝ))
  have hbox : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_unitCube] with x hx j
    rw [abs_of_nonneg (hx j).1]
    exact (hx j).2
  have hbounds : RieszBounds μ (fun i => e (ξ i)) 1 1 := by
    intro s c
    have h := integral_norm_sum_sq_of_orthonormal vecOne_cube.memLp
      (fun i j => by
        simpa [funext_iff,vecOne,intVec] using integral_unitCube_conj_e_mul_e
          (fun _ : Fin 1 => i) (fun _ => j)) s c
    exact ⟨by rw [one_mul]; exact h.ge, by rw [one_mul]; exact h.le⟩
  have hθ : (Real.exp (2 * π * 1 * (a / 2)) ^ 1 - 1) * Real.sqrt 1 < Real.sqrt 1 := by
    have he : Real.exp (2 * π * 1 * (a / 2)) < 2 := by
      rw [← Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.log_two_gt_d9, Real.pi_lt_four]
    rw [Real.sqrt_one, mul_one, pow_one]
    linarith
  obtain ⟨h,hi⟩ := isRieszFamily_perturb zero_le_one (by positivity : 0 ≤ a / 2)
    hbox (ξ := ξ) vecOne_cube one_pos le_rfl hbounds hθ ζ (fun i _ => small_error ha i)
  exact ⟨unit_osc_series ζ h, fun i j he => hi (by simp [ζ,he])⟩


theorem line_real (S : Set U) (Γ : Set ℤ) :
    LineBasis S Γ ↔ IsRieszFamily (volume.restrict (Subtype.val '' S))
      (fun n : Γ => fun x : ℝ => osc ((n.val : ℝ) * x)) := by
  let v : U → ℝ := Subtype.val
  have he : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hm : unitMeasure.map v = volume.restrict (Ico 0 1) := val_map
  have hs : v '' S ⊆ Ico (0 : ℝ) 1 := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have h := he.restrict_map unitMeasure (v '' S)
  rw [hm, Set.preimage_image_eq _ he.injective, Measure.restrict_restrict'
    measurableSet_Ico, Set.inter_eq_self_of_subset_left hs] at h
  change _ ↔ IsRieszFamily (volume.restrict (v '' S)) _
  rw [h, isRieszFamily_map_iff he]
  rfl

theorem image_start {a : ℝ} (ha : a ≤ 1) :
    (Subtype.val '' start a) = Ico (0 : ℝ) a := by
  ext x
  exact ⟨by rintro ⟨t,ht,rfl⟩; exact ⟨t.property.1,ht⟩,
    fun hx => ⟨⟨x,hx.1,hx.2.trans_le ha⟩,hx.2,rfl⟩⟩

theorem short_basis {a : ℝ} (ha : 0 < a) (hb : a ≤ 1 / 10) :
    ∃ Γ, LineBasis (start a) Γ := by
  obtain ⟨h,hi⟩ := short_perturb ha hb
  let r := fun n : ℤ => round ((n : ℝ) / a)
  let T := fun x : ℝ => a * x
  have he : MeasurableEmbedding T := (show Measurable T by unfold T; fun_prop).measurableEmbedding
    (fun _ _ h => mul_left_cancel₀ ha.ne' h)
  have hm : (volume : Measure ℝ).map T = ENNReal.ofReal a⁻¹ • volume := by
    simpa [T, smul_eq_mul, abs_of_pos (inv_pos.mpr ha)]
      using Measure.map_addHaar_smul (volume : Measure ℝ) ha.ne'
  have hp : T ⁻¹' (Ico 0 a) = Ico (0 : ℝ) 1 := by
    ext x; simp [T, mul_nonneg_iff_of_pos_left ha, mul_lt_iff_lt_one_right ha]
  refine ⟨Set.range r, ?_⟩
  rw [line_real, image_start (by linarith), transfer he hm (by positivity)
    ENNReal.ofReal_ne_top, hp, ← val_map,
    isRieszFamily_map_iff (MeasurableEmbedding.subtype_coe measurableSet_Ico)]
  apply (h.comp_equiv (Equiv.ofInjective r hi).symm).congr
  funext n x
  have hn : r ((Equiv.ofInjective r hi).symm n) = n.val := Equiv.apply_ofInjective_symm hi n
  change osc (a * (r _ : ℝ) * x.val) = osc ((n.val : ℝ) * (a * x.val))
  rw [hn]
  congr 1
  ring

end RieszBases.Folding
