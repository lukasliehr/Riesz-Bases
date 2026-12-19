module

public import RieszBases.Sufficiency.Criterion.Stage
public import RieszBases.Sufficiency.Criterion.Tensor

@[expose] public section

/-!
# The sampling isomorphism in synthesis coordinates

Each model row is either a selected original column or an added layer
column. At a sample point its value is conjugated and multiplied by
the associated modulated lattice exponential on the cell.
-/
open Set MeasureTheory Filter
open scoped ENNReal ComplexConjugate

noncomputable section
namespace RieszBases.Criterion.Stage

variable {d N J : ℕ} {P A Z : Set (Space d)}

theorem full_lattice (hN : 0 < N) : IsRieszFamily (baseMeasure N d)
    (fun n : Index d => e (freq N n)) := by
  obtain ⟨he,c,hc,ht,hm⟩ := Folding.scaled_map d hN
  rw [baseMeasure,Measure.restrict_congr_set cube_ae_cell,
    ← isRieszFamily_smul_measure_iff hc ht,← hm,isRieszFamily_map_iff he]
  exact Folding.cube_full.congr (by funext n x; exact (Folding.e_scaledEmbed hN n x).symm)

variable (M : Stage N P A Z J)

abbrev modelMeasure := ((baseMeasure N d).prod Measure.count).restrict M.region

abbrev G := Lp ℂ 2 M.modelMeasure

structure Samples where
  s : ℕ → M.patch.locus
  Γ : M.slot → Set (Index d)
  prefixBasis : ∀ D : Set M.allRows, LinearIndependent ℂ (fun r : D => M.v r.val) →
    IsRieszFamily (Measure.count.restrict D)
      (fun j : {j : M.slot | j.val < D.ncard} => fun r => conj (M.v r (s j.val)))
  bases : ∀ j, IsRieszFamily ((baseMeasure N d).restrict (M.level j))
    (fun n : Γ j => e (freq N n))

theorem samples : Nonempty M.Samples := by
  obtain ⟨s,hs⟩ := M.patch.prefix_bases M.v
    (fun r => M.steps.value_eval M.patch r.val)
  choose Γ hΓ using M.level_basis
  exact ⟨⟨s,Γ,hs,hΓ⟩⟩

namespace Samples

variable {M} (F : M.Samples)

def picks : Set (M.slot × Index d) := {p | p.2 ∈ F.Γ p.1}

def ξ (p : F.picks) : Space d := (F.s p.val.1).val + freq N p.val.2

def column (p : F.picks) (z : Space d × M.allRows) : ℂ :=
  e (F.ξ p) z.1 * conj (M.v z.2 (F.s p.val.1))

theorem basis : IsRieszFamily M.modelMeasure F.column := by
  let φ := fun (i : M.slot) r => conj (M.v r (F.s i))
  let ψ := fun (i : M.slot) (n : Index d) => e ((F.s i).val + freq N n)
  have hφ (i : M.slot) : MemLp (φ i) 2 Measure.count := by
    exact (memLp_two_iff_integrable_sq_norm
      (measurable_of_countable _).aestronglyMeasurable).mpr
      (integrable_count_iff.mpr (hasSum_fintype _).summable)
  have hψ (i : M.slot) : IsRieszFamily (baseMeasure N d) (ψ i) := by
    apply (Folding.modulate (full_lattice M.pos) (measurable_e (F.s i).val)
      (norm_e _)).congr
    funext n y
    exact (e_add_left _ _ _).symm
  have hb (i : M.slot) : IsRieszFamily ((baseMeasure N d).restrict (M.level i))
      (fun n : F.Γ i => ψ i n) := by
    apply (Folding.modulate (F.bases i) (measurable_e (F.s i).val) (norm_e _)).congr
    funext n y
    exact (e_add_left _ _ _).symm
  have he (y : Space d) :
      IsRieszFamily (Measure.count.restrict (Folding.sectionAt M.region y))
        (fun i : {i | y ∈ M.level i} => φ i) :=
    F.prefixBasis _ (M.pattern_independent y)
  exact tensor_basis_finite M.measurable_region M.level_measurable M.level_chain hφ hψ he hb

end Samples
end RieszBases.Criterion.Stage
