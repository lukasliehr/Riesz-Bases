module

public import RieszBases.Necessity.Ridge.Reduce
public import RieszBases.Necessity.Cutoff.CornerWords

@[expose] public section

/-!
# The concrete corner algebra for the normalized construction
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

theorem hasTransverse_of_small {n : ℕ} (h : ∀ (D : Data n) (v w : E^2) (a b : ℝ),
    (∀ z, ⟪v,z⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 → z = 0) →
    ∀ T, D.Word T → Cancellation.Small D.cornerAlgebra D.Ω (D.line v a * T * D.line w b)) :
    HasTransverse n := by
  intro D
  refine ⟨D.cornerAlgebra, ?_⟩
  exact {
    corner := D.corner
    cut := fun hB => D.cut_mem_cornerAlgebra hB
    left := D.left_mem_cornerAlgebra
    closed := D.isClosed_cornerAlgebra
    mem := fun _ hT => D.word_mem_cornerAlgebra hT
    small := h D
  }

end RieszBases.Ridge
