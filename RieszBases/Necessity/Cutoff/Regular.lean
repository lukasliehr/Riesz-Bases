module

public import RieszBases.Necessity.Cutoff.Algebra
public import RieszBases.Necessity.Cutoff.TraceTests

@[expose] public section

/-!
# Bounded vectors in the regular representation

A vector defines a bounded left operator precisely when its right
translates satisfy the corresponding bound. This criterion applies
directly to limits and to averages of automorphisms.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Suspension.Data

variable {n : ℕ} (D : Data n)

def finite : Cutoff.TraceSpace D.W where
  A := D.algebra
  Ω := D.Ω
  norm_one := D.norm_Ω
  trace := fun _ h _ g => D.vacuum_trace h g

theorem finite_vec (x : D.algebra) : D.finite.vec x = (x : D.W →L[ℂ] D.W) D.Ω := rfl

theorem finite_dense : DenseRange D.finite.vec := by
  let V := (LinearMap.range D.finite.vec).topologicalClosure
  have he : V = ⊤ := by
    let : CompleteSpace V := (LinearMap.range D.finite.vec).isClosed_topologicalClosure.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro x hx
    apply D.total
    intro g hm hb i
    exact Submodule.inner_left_of_mem_orthogonal
      (show (D.left g hm hb * D.twist 0 i) D.Ω ∈ V from
        subset_closure (LinearMap.mem_range_self D.finite.vec
          ⟨_, mul_mem (D.elem_mem (.coeff g hm hb)) (D.elem_mem (.tail i))⟩)) hx
  intro x
  change x ∈ V
  rw [he]
  exact Submodule.mem_top

theorem eq_on_vec {T U : D.W →L[ℂ] D.W} (h : ∀ x : D.algebra, T (D.finite.vec x) = U (D.finite.vec x)) :
    T = U := by
  exact DFunLike.ext' (D.finite_dense.equalizer T.continuous U.continuous (funext h))

theorem right_comm {T U : D.W →L[ℂ] D.W} (hT : T ∈ D.algebra) (hU : U ∈ D.algebra) :
    D.right T * U = U * D.right T := by
  apply D.eq_on_vec
  intro x
  exact (D.right_mul_Ω hT (mul_mem hU x.property)).trans
    (congrArg U (D.right_mul_Ω hT x.property).symm)

theorem finite_faithful : Function.Injective D.finite.vec := by
  intro x y he
  have h : (x : D.W →L[ℂ] D.W) = (y : D.W →L[ℂ] D.W) := by
    apply D.eq_on_vec
    intro z
    have hx : (x : D.W →L[ℂ] D.W) ∈ D.algebra := x.property
    have hy : (y : D.W →L[ℂ] D.W) ∈ D.algebra := y.property
    exact (D.right_mul_Ω z.property hx).symm.trans
      ((congrArg (D.right z) he).trans (D.right_mul_Ω z.property hy))
  exact Subtype.ext h


def rightOrbit (z : D.W) : D.algebra →ₗ[ℂ] D.W where
  toFun x := D.right x z
  map_add' := by
    intro x y
    exact (congrArg (fun T : D.W →L[ℂ] D.W => D.reflect (T (D.reflect z)))
      (star_add (x : D.W →L[ℂ] D.W) (y : D.W →L[ℂ] D.W))).trans (D.reflect_add _ _)
  map_smul' := by
    intro c x
    refine (congrArg (fun T : D.W →L[ℂ] D.W => D.reflect (T (D.reflect z)))
      (star_smul c (x : D.W →L[ℂ] D.W))).trans ?_
    exact (D.reflect_smul (conj c) _).trans
      (congrArg (fun t : ℂ => t • D.right x z) (Complex.conj_conj c))

theorem exists_left {z : D.W} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : D.algebra, ‖D.right x z‖ ≤ C * ‖D.finite.vec x‖) :
    ∃ T : D.W →L[ℂ] D.W, T ∈ D.algebra ∧ T D.Ω = z ∧ ‖T‖ ≤ C := by
  let T := (D.rightOrbit z).extendOfNorm D.finite.vec
  have he (x : D.algebra) : T (D.finite.vec x) = D.right x z :=
    LinearMap.extendOfNorm_eq (f := D.rightOrbit z) D.finite_dense ⟨C,h⟩ x
  refine ⟨T, ?_, ?_, LinearMap.opNorm_extendOfNorm_le (f := D.rightOrbit z)
    D.finite_dense hC h⟩
  · rw [mem_algebra]
    intro X hX
    apply D.eq_on_vec
    intro x
    let a : D.algebra := ⟨X, D.elem_mem hX⟩
    have hh : D.right X (D.finite.vec x) = D.finite.vec (x * a) :=
      D.right_mul_Ω (D.elem_mem hX) x.property
    have h₁ := congrArg (D.right X) (he x)
    have h₂ := (congrArg T hh).trans (he (x * a))
    have h₃ := congrArg (fun Z : D.W →L[ℂ] D.W => Z z) (D.right_mul x X)
    exact h₁.trans (h₂.trans h₃).symm
  · refine (he (1 : D.algebra)).trans ?_
    change D.right 1 z = z
    rw [right_apply, star_one, one_apply_eq_self, D.reflect_reflect]

end RieszBases.Suspension.Data
