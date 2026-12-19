module

public import RieszBases.Necessity.Cutoff.Translation
public import RieszBases.Necessity.Suspension.Patches

@[expose] public section

/-!
# Projection onto a line-invariant algebra

Discrete spectral averages preserve the right-orbit bound. Thus projection
sends every bounded vector to a bounded vector, and this includes the
joint fixed projection for a transverse pair of lines.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Suspension.Data

open Cutoff

set_option maxHeartbeats 200000

local notation "E^" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (D : Data n)

theorem scalar_pack (v : E^2) (s : ℝ) :
    (D.scalar (pack v 0)).flow s = D.twist (s • v) 0 := by
  have hh : s • pack v (0:Tail n) = pack (s • v) 0 := by
    refine ext_inner_right ℝ fun y => ?_
    rw [real_inner_smul_left, inner_pack_zero, inner_pack_zero, real_inner_smul_left]
  refine (D.scalar_flow (pack v 0) s).trans ((congrArg
    (fun z => D.U.conjStarAlgEquiv (Suspension.flow D.R z)) hh).trans ?_)
  refine ContinuousLinearMap.ext fun x => ?_
  exact (D.U_flow (s • v) 0 (D.U.symm x)).trans
    (congrArg (D.twist (s • v) 0) (D.U.apply_symm_apply x))

theorem pack_proj (v : E^2) :
    (D.scalar (pack v 0)).proj (measurableSet_singleton 0) = D.fixed v := by
  refine (D.scalar_proj _ _).trans (congrArg D.cut ?_)
  unfold lineSet
  ext x
  simp only [Set.mem_ofPred_eq, inner_pack_zero, Set.mem_singleton_iff]

theorem average_fixed (v : E^2) (x : D.W) :
    Tendsto (fun k => avg k (fun t => D.twist (t • v) 0 x)) atTop (𝓝 (D.fixed v x)) := by
  have h := (D.scalar (pack v 0)).avg_flow x
  simpa only [D.scalar_pack, D.pack_proj] using h


end RieszBases.Suspension.Data
