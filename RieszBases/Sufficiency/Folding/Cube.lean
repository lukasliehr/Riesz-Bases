module

public import RieszBases.Sufficiency.Folding.Short

@[expose] public section

/-!
# Product cubes as half-open fundamental domains
-/
open Set MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace RieszBases.Folding

abbrev Cube (d : ℕ) := Fin d → U
abbrev Freq (d : ℕ) := Fin d → ℤ
abbrev cubeMeasure (d : ℕ) := Measure.pi (fun _ : Fin d => unitMeasure)

variable {d : ℕ}

local notation "E^" d => EuclideanSpace ℝ (Fin d)

def embed (x : Cube d) : E^d := WithLp.toLp 2 (fun i => (x i).val)

theorem embed_map :
    (cubeMeasure d).map embed = volume.restrict (unitCube d) := by
  let v : U → ℝ := Subtype.val
  have h : MeasurePreserving v unitMeasure (volume.restrict (Ico 0 1)) :=
    ⟨measurable_subtype_coe,val_map⟩
  have H := measurePreserving_pi (fun _ : Fin d => unitMeasure)
    (fun _ => volume.restrict (Ico (0 : ℝ) 1)) (f := fun _ => v) (fun _ => h)
  let T := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he : T ⁻¹' unitCube d = Set.univ.pi (fun _ => Icc (0 : ℝ) 1) := by
    ext x; simp [T,unitCube,Pi.le_def,forall_and]
  have hm : (volume : Measure (Fin d → ℝ)).map T = volume :=
    (PiLp.volume_preserving_toLp (Fin d)).map_eq
  change (cubeMeasure d).map (T ∘ (fun x i => v (x i))) = _
  rw [← Measure.map_map T.measurable H.measurable,H.map_eq, ← hm,T.restrict_map,he]
  change _ = ((Measure.pi (fun _ : Fin d => volume)).restrict _).map T
  rw [Measure.restrict_pi_pi]
  simp_rw [Measure.restrict_congr_set Ico_ae_eq_Icc]

theorem embed_measurable : MeasurableEmbedding (embed (d := d)) := by
  refine (show Measurable (embed (d := d)) by unfold embed; fun_prop).measurableEmbedding ?_
  intro x y he
  funext i
  exact Subtype.ext (congrArg (fun z : E^d => z i) he)

def wave (n : Freq d) (x : Cube d) := ∏ i, tone (n i) (x i)

theorem e_embed (n : Freq d) (x : Cube d) : e (intVec n) (embed x) = wave n x := by
  simp only [wave,tone,osc,e,PiLp.inner_apply,← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [intVec,embed]
  ring

theorem cube_full : IsRieszFamily (cubeMeasure d) wave := by
  have h := isRieszFamily_unitCube (d := d)
  rw [← embed_map, isRieszFamily_map_iff embed_measurable] at h
  exact h.congr (by funext n x; exact e_embed n x)

abbrev splitCube (d : ℕ) : Cube (d+1) ≃ᵐ U × Cube d :=
  MeasurableEquiv.piFinSuccAbove (fun _ => U) 0

def splitFreq (d : ℕ) : Freq (d+1) ≃ ℤ × Freq d :=
  (Fin.consEquiv (fun _ => ℤ)).symm

theorem splitCube_apply (x : Cube (d+1)) :
    splitCube d x = (x 0, fun i => x i.succ) := by
  change (x 0, fun i => x (Fin.succAbove 0 i)) = _
  simp

theorem splitCube_map :
    (cubeMeasure (d+1)).map (splitCube d) = unitMeasure.prod (cubeMeasure d) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => unitMeasure) 0).map_eq

theorem wave_succ (n : Freq (d+1)) (x : Cube (d+1)) :
    wave n x = axis wave (splitFreq d n) (splitCube d x) := by
  rw [splitCube_apply]
  unfold wave
  rw [Fin.prod_univ_succ]
  rfl

theorem split_transfer {I : Type*} (p : I → Freq (d+1)) (S : Set (U × Cube d)) :
    IsRieszFamily ((unitMeasure.prod (cubeMeasure d)).restrict S)
      (fun i => axis wave (splitFreq d (p i))) ↔
    IsRieszFamily ((cubeMeasure (d+1)).restrict (splitCube d ⁻¹' S))
      (fun i => wave (p i)) := by
  rw [← splitCube_map, (splitCube d).restrict_map,
    isRieszFamily_map_iff (splitCube d).measurableEmbedding]
  simp only [Function.comp_def,← wave_succ]

theorem axis_full : IsRieszFamily (unitMeasure.prod (cubeMeasure d)) (axis wave) := by
  have h := (split_transfer (splitFreq d).symm Set.univ).mpr
    (by rw [Set.preimage_univ, Measure.restrict_univ]; exact cube_full.comp_equiv _)
  simpa using h

end RieszBases.Folding
