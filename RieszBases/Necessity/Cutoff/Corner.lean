module

public import RieszBases.Necessity.Cutoff.Expectation

@[expose] public section

/-!
# The finite invariant corner

The algebra for the cancellation argument is the commutant of right
multiplication by the joint fixed algebra. Its compressed trace identity
uses the density of bounded joint vectors.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (D : Data n)

def Joint (x : D.algebra) : Prop := D.joint (D.finite.vec x) = D.finite.vec x

def Fixed (v : E^2) (x : D.algebra) : Prop := D.fixed v (D.finite.vec x) = D.finite.vec x

theorem joint_iff_action (x : D.algebra) :
    D.Joint x ↔ ∀ v, D.action v x = x := by
  simp only [Joint, D.joint_iff, D.action_eq_iff]

theorem fixed_iff_action (v : E^2) (x : D.algebra) :
    D.Fixed v x ↔ ∀ t : ℝ, D.action (t • v) x = x := by
  simp only [Fixed, D.fixed_iff, D.action_eq_iff]

theorem joint_star {x : D.algebra} (h : D.Joint x) : D.Joint (star x) := by
  rw [joint_iff_action]
  intro v
  exact ((D.action v).map_star' x).trans (congrArg star ((D.joint_iff_action x).mp h v))

theorem fixed_star {v : E^2} {x : D.algebra} (h : D.Fixed v x) : D.Fixed v (star x) := by
  rw [fixed_iff_action]
  intro t
  exact ((D.action (t • v)).map_star' x).trans (congrArg star ((D.fixed_iff_action _ x).mp h t))

def cornerAlgebra : StarSubalgebra ℂ (D.W →L[ℂ] D.W) :=
  StarSubalgebra.centralizer ℂ {R | ∃ x : D.algebra, D.Joint x ∧ D.right x = R}

theorem mem_cornerAlgebra {T : D.W →L[ℂ] D.W} :
    T ∈ D.cornerAlgebra ↔ ∀ x : D.algebra, D.Joint x → D.right x * T = T * D.right x := by
  unfold cornerAlgebra
  refine Iff.trans (StarSubalgebra.mem_centralizer_iff ℂ) ?_
  constructor
  · exact fun h x hx => (h _ ⟨x, hx, rfl⟩).1
  rintro h _ ⟨x, hx, rfl⟩
  refine ⟨h x hx, ?_⟩
  exact (congrArg (fun U => U * T) (D.star_right x)).trans
    ((h (star x) (D.joint_star hx)).trans (congrArg (fun U => T * U) (D.star_right x).symm))

theorem algebra_le_cornerAlgebra : D.algebra ≤ D.cornerAlgebra :=
  fun _ h => D.mem_cornerAlgebra.mpr fun x _ => D.right_comm x.property h

theorem left_mem_cornerAlgebra (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) :
    D.left g hm hb ∈ D.cornerAlgebra := D.algebra_le_cornerAlgebra (D.elem_mem (.coeff _ _ _))


theorem joint_inner {x : D.W} (hx : D.joint x = x) (y : D.W) :
    ⟪x, D.joint y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have hh : ContinuousLinearMap.adjoint D.joint = D.joint :=
    (ContinuousLinearMap.star_eq_adjoint _).symm.trans D.joint_proj.isSelfAdjoint.star_eq
  exact (ContinuousLinearMap.adjoint_inner_left D.joint y x).symm.trans
    (congrArg (fun u => ⟪u,y⟫_ℂ) ((congrArg (fun T : D.W →L[ℂ] D.W => T x) hh).trans hx))

theorem eq_joint {x y : D.W} (hx : D.joint x = x) (hy : D.joint y = y)
    (h : ∀ a : D.algebra, D.Joint a → ⟪x, D.finite.vec a⟫_ℂ = ⟪y, D.finite.vec a⟫_ℂ) :
    x = y := by
  refine ext_inner_right ℂ fun z => ?_
  have he : (fun t => ⟪x,t⟫_ℂ) = fun t => ⟪y,t⟫_ℂ := by
    refine D.finite_dense.equalizer (by fun_prop) (by fun_prop) ?_
    funext a
    have hh := h (D.jointExpect a) (D.jointExpect_fixed a)
    have hx' := (congrArg (fun u => ⟪x,u⟫_ℂ) (D.vec_jointExpect a)).trans
      (D.joint_inner hx (D.finite.vec a))
    have hy' := (congrArg (fun u => ⟪y,u⟫_ℂ) (D.vec_jointExpect a)).trans
      (D.joint_inner hy (D.finite.vec a))
    exact hx'.symm.trans (hh.trans hy')
  exact congrFun he z

theorem corner_reflect {T : D.W →L[ℂ] D.W} (hT : T ∈ D.cornerAlgebra) :
    D.joint (star T D.Ω) = D.reflect (D.joint (T D.Ω)) := by
  have he (z : D.W) : D.joint (D.joint z) = D.joint z :=
    congrArg (fun U : D.W →L[ℂ] D.W => U z) D.joint_proj.isIdempotentElem.eq
  refine D.eq_joint (he _) ((D.joint_iff _).mpr ?_) ?_
  · intro v
    rw [← reflect_twist, (D.joint_iff _).mp (he _) v]
  intro a ha
  have hh : T ((a : D.W →L[ℂ] D.W) D.Ω) = D.right a (T D.Ω) := by
    exact (congrArg T (D.right_Ω a.property).symm).trans
      (congrArg (fun U : D.W →L[ℂ] D.W => U D.Ω) (D.mem_cornerAlgebra.mp hT a ha).symm)
  have hj : D.joint (D.reflect (D.finite.vec a)) = D.reflect (D.finite.vec a) := by
    have e : D.finite.vec (star a) = D.reflect (D.finite.vec a) := D.star_Ω a.property
    exact (congrArg D.joint e.symm).trans ((D.joint_star ha).trans e)
  have hflip (u v : D.W) : ⟪D.reflect u,v⟫_ℂ = ⟪D.reflect v,u⟫_ℂ := by
    simpa only [reflect_reflect] using (D.inner_reflect v (D.reflect u)).symm
  have hl : ⟪D.joint (star T D.Ω), D.finite.vec a⟫_ℂ = ⟪star T D.Ω, D.finite.vec a⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (D.joint_inner ha (star T D.Ω))
  refine hl.trans ((D.star_Ω_test hh).trans ?_)
  exact (hflip _ _).trans ((D.joint_inner hj (T D.Ω)).symm.trans
    (hflip (D.finite.vec a) (D.joint (T D.Ω))))

theorem corner : Cancellation.Corner D.cornerAlgebra D.Ω D.joint where
  proj := D.joint_proj
  trace := by
    intro T hT
    exact ((congrArg norm (D.corner_reflect hT)).trans (D.norm_reflect _)).symm

end RieszBases.Suspension.Data
