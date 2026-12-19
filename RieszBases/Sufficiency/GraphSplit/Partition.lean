module

public import RieszBases.Sufficiency.GraphSplit.Cost

@[expose] public section

/-!
# Cost of a mesh of parallel subtiles
-/
open Set MeasureTheory Filter
open scoped Pointwise

noncomputable section
namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {N d : ℕ} {P : Set (Space d)} {T : Tile d} {I : Finset (Fin d)}
    {r : Fin d → ℝ} (q : Mesh T I r)

theorem Mesh.cost_sum (P : Set (Space d)) (hN : 0 < N) :
    ∑ i, (q.cell i).cost P N = T.cost P N := by
  classical
  have hh : ∀ᵐ x ∂volume,
      ∑ i, flag (P ∩ (q.cell i).carrier) x = 1 * flag (P ∩ T.carrier) x := by
    filter_upwards [ae_all_iff.mpr (fun i => (q.cell i).ae_interior)] with x hx
    by_cases h : x ∈ P ∩ T.carrier
    · obtain ⟨i,hi⟩ := q.cover h.2
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
        flag_of_mem (show x ∈ P ∩ (q.cell i).carrier from ⟨h.1,hi⟩),flag_of_mem h,one_mul]
      intro j _ hji
      apply flag_of_notMem
      intro hj
      exact Set.disjoint_left.mp (q.sep hji) ((iff_of_eq (hx j)).mpr hj.2)
        ((iff_of_eq (hx i)).mpr hi)
    · rw [flag_of_notMem h,mul_zero]
      exact Finset.sum_eq_zero fun i _ => flag_of_notMem
        (fun hi => h ⟨hi.1,q.cell_sub i hi.2⟩)
  have he := changeCost_count hN T.delta
    (fun i _ => (q.cell i).bounded.subset Set.inter_subset_right)
    (T.bounded.subset Set.inter_subset_right) hh
  rw [one_smul] at he
  exact he

end RieszBases.Construction.Subdivision
