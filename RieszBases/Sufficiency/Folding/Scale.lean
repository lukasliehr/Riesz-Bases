module

public import RieszBases.Sufficiency.Folding.Grid

@[expose] public section

/-!
# Dilate the cube and its integer frequencies
-/
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace

noncomputable section
namespace RieszBases.Folding

variable {d N : ℕ}

local notation "E^" d => EuclideanSpace ℝ (Fin d)

def cell (N d : ℕ) : Set (E^d) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (N : ℝ)}

def scaledEmbed (N : ℕ) (x : Cube d) : E^d := (N : ℝ)⁻¹ • embed x

theorem scaled_map (d : ℕ) (hN : 0 < N) :
    MeasurableEmbedding (scaledEmbed (d := d) N) ∧
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ (cubeMeasure d).map (scaledEmbed N) =
      c • volume.restrict (cell N d) := by
  let D := fun x : E^d => (N : ℝ)⁻¹ • x
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hD : MeasurableEmbedding D := (show Measurable D by unfold D; fun_prop).measurableEmbedding
    (fun x y h => by
      have := congrArg (fun z : E^d => (N : ℝ) • z) h
      simpa [D, smul_inv_smul₀ hn.ne'] using this)
  have he : D ⁻¹' cell N d = unitCube d := by
    ext x
    simp only [Set.mem_preimage,D,cell,unitCube,Set.mem_ofPred,PiLp.smul_apply,smul_eq_mul]
    apply forall_congr'
    intro i
    rw [mul_nonneg_iff_of_pos_left (inv_pos.mpr hn),← div_eq_inv_mul,
      div_le_div_iff_of_pos_right hn]
  refine ⟨hD.comp embed_measurable, ENNReal.ofReal
    |(((N : ℝ)⁻¹ ^ Module.finrank ℝ (E^d))⁻¹)|, by positivity, ENNReal.ofReal_ne_top, ?_⟩
  change (cubeMeasure d).map (D ∘ embed) = _
  rw [← Measure.map_map hD.measurable embed_measurable.measurable, embed_map,
    ← he, ← hD.restrict_map, Measure.map_addHaar_smul volume (inv_ne_zero hn.ne'),
    Measure.restrict_smul]

theorem e_scaledEmbed (hN : 0 < N) (n : Freq d) (x : Cube d) :
    e ((N : ℝ) • intVec n) (scaledEmbed N x) = wave n x := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← e_embed, e, e, scaledEmbed, real_inner_smul_left, real_inner_smul_right,
    mul_inv_cancel_left₀ hn]

theorem lattice_basis_onGrid (hN : 0 < N) (S : Set (E^d)) {g : Grid d}
    (h : OnGrid g (scaledEmbed N ⁻¹' S)) :
    ∃ Γ : Set (Fin d → ℤ), IsRieszFamily (volume.restrict (S ∩ cell N d))
      (fun n : Γ => e ((N : ℝ) • intVec n)) := by
  obtain ⟨_,Γ,hΓ,_⟩ := grid_coherent d g (fun _ : Unit => scaledEmbed N ⁻¹' S) (fun _ => h)
  obtain ⟨he,c,hc,ht,hm⟩ := scaled_map d hN
  refine ⟨Γ (),?_⟩
  have hr : (volume.restrict (cell N d)).restrict S = volume.restrict (S ∩ cell N d) := by
    have hc' : MeasurableSet (cell N d) :=
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
        (MeasurableSet.univ_pi' (X := fun _ : Fin d => ℝ) fun _ =>
          measurableSet_Icc (a := 0) (b := 1 / (N : ℝ)))
    exact Measure.restrict_restrict' hc'
  rw [← hr, transfer he hm hc ht]
  exact (hΓ ()).congr (by funext n x; exact (e_scaledEmbed hN n x).symm)

end RieszBases.Folding
