module

public import RieszBases.Necessity.Cutoff.ProductTests
public import RieszBases.Necessity.Cutoff.Motion

@[expose] public section

/-!
# Transverse smallness in the suspension

The two line eigenprojections are factored through their zero-frequency
projections. After absorbing the bounded patch operators into the word,
the first fixed projection is a single vanishing test.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Suspension.Data

open Cutoff Cancellation

local notation "E^" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (D : Data n)

theorem norm_fixed (v : E^2) : ‖D.fixed v‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, ← pack_proj]
  exact Model.norm_proj_le _ _ _

theorem fixed_mem_cornerAlgebra (v : E^2) : D.fixed v ∈ D.cornerAlgebra :=
  D.cut_mem_cornerAlgebra (measurableSet_lineSet v 0)

theorem small_fixed (v w : E^2)
    (hind : ∀ z, ⟪v,z⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 → z = 0)
    {T : D.W →L[ℂ] D.W} (hT : (D.lineSpace v).relative.Preserves T) :
    Cancellation.Small D.cornerAlgebra D.Ω (D.fixed v * T * D.fixed w) := by
  refine hT.small ?_ ?_
  · intro x hx
    have he := ((D.lineSpace v).null_iff _).mp hx |>.2 1
    have hh : (D.lineSpace v).test 1 = D.fixed v := by
      change D.fixed v * star (1 : D.W →L[ℂ] D.W) = _
      rw [star_one, mul_one]
    rw [hh] at he
    exact he
  intro S hm hs
  refine D.row_null hind (fun j => mul_mem (D.fixed_mem_cornerAlgebra w) (hm j))
    (hs.mul_left (D.norm_fixed w)) ?_
  intro j
  exact congrArg (fun U : D.W →L[ℂ] D.W => U (S j D.Ω))
    (D.fixed_proj w).isIdempotentElem.eq

theorem small_transverse (v w : E^2) (a b : ℝ)
    (hind : ∀ z, ⟪v,z⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 → z = 0)
    {T : D.W →L[ℂ] D.W} (hT : D.Word T) :
    Cancellation.Small D.cornerAlgebra D.Ω (D.line v a * T * D.line w b) := by
  let G := (D.linePatch v a).op
  let H := (D.linePatch w b).op
  have hG : D.Word G := .left _ _ _
  have hH : D.Word H := .left _ _ _
  have hm : H ∈ D.cornerAlgebra := D.left_mem_cornerAlgebra _ _ _
  have hs := D.small_fixed v w hind (D.word_preserves v ((hG.adj.mul hT).mul hH))
  rw [D.line_factor v a, D.line_factor w b]
  simpa only [G, H, mul_assoc] using (hs.mul_left G).mul_right (star_mem hm)

end RieszBases.Suspension.Data
