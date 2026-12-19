module

public import RieszBases.Necessity.Suspension.Vacuum
public import RieszBases.Necessity.Twisted

@[expose] public section

/-!
# Reflection and the right operators in the suspension
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (D : Data n)

theorem koop_comp (v w : E^2) (m k : Tail n) (x : Lp ℂ 2 D.μ) :
    D.koop v m (D.koop w k x) = D.koop (v+w) (m+k) x := by
  refine Lp.ext ?_
  filter_upwards [D.coeFn_koop v m (D.koop w k x), D.coeFn_koop (v+w) (m+k) x,
    (D.measurePreserving_act v m).quasiMeasurePreserving.ae_eq_comp (D.coeFn_koop w k x)]
    with y a b c
  simp only [Function.comp_apply] at c
  rw [a, b, act_add, c]

theorem koop_zero (x : Lp ℂ 2 D.μ) : D.koop 0 0 x = x := by
  refine Lp.ext ?_
  simpa only [D.act_zero] using D.coeFn_koop 0 0 x

theorem koop_star (v : E^2) (m : Tail n) (x : Lp ℂ 2 D.μ) :
    D.koop v m (star x) = star (D.koop v m x) := by
  refine Lp.ext ?_
  filter_upwards [D.coeFn_koop v m (star x), D.coeFn_koop v m x, Lp.coeFn_star (D.koop v m x),
    (D.measurePreserving_act v m).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star x)]
    with y a b c e
  simp only [Function.comp_apply, Pi.star_apply] at e
  rw [a, e, c, Pi.star_apply, b]

theorem twist_mul (v w : E^2) (m k : Tail n) :
    D.twist v m * D.twist w k = D.twist (v+w) (m+k) := by
  ext x i : 3
  rw [mul_apply_eq_comp, twist_apply, twist_apply, twist_apply, koop_comp, sub_sub]

theorem twist_zero : D.twist 0 0 = 1 := by
  ext x i : 3
  rw [twist_apply, koop_zero, sub_zero, one_apply_eq_self]

private theorem star_eq_inverse {R : Type*} [Monoid R] [Star R] (x y : R)
    (h : star x * x = 1) (g : x * y = 1) : star x = y := by
  calc
    _ = star x * (x * y) := by rw [g, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]


theorem star_twist (v : E^2) (m : Tail n) : star (D.twist v m) = D.twist (-v) (-m) := by
  have he : star (D.twist v m) * D.twist v m = 1 := by
    let T : D.W →ₗᵢ[ℂ] D.W := ⟨(D.twist v m).toLinearMap, D.norm_twist v m⟩
    ext1 x
    refine ext_inner_left ℂ fun y => ?_
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self]
    exact T.inner_map_map _ _
  have hh : D.twist (v + -v) (m + -m) = D.twist 0 0 :=
    congrArg₂ D.twist (add_neg_cancel v) (add_neg_cancel m)
  exact star_eq_inverse (D.twist v m) (D.twist (-v) (-m)) he
    ((D.twist_mul v (-v) m (-m)).trans (hh.trans D.twist_zero))

def conjEntries (x : D.W) : D.W :=
  ⟨fun i => star (x i), by
    refine memℓp_norm_iff.mp ?_
    simp only [norm_star_Lp]
    exact memℓp_norm_iff.mpr (lp.memℓp x)⟩

def reflect (x : D.W) : D.W :=
  lpTwist (Equiv.neg _) (fun i => (D.koop 0 i).toContinuousLinearMap)
    (fun _ z => ((D.koop _ _).norm_map z).le) (D.conjEntries x)

theorem reflect_apply (x : D.W) (i : Tail n) :
    D.reflect x i = D.koop 0 i (star (x (-i))) := rfl

@[simp] theorem reflect_reflect (x : D.W) : D.reflect (D.reflect x) = x := by
  ext i : 2
  rw [reflect_apply, reflect_apply, ← koop_star, star_star, neg_neg, koop_comp,
    zero_add, add_neg_cancel, koop_zero]

theorem inner_reflect (x y : D.W) : ⟪D.reflect x, D.reflect y⟫_ℂ = ⟪y,x⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp_rw [reflect_apply, LinearIsometry.inner_map_map, inner_star_star_Lp]
  exact (Equiv.neg (Tail n)).tsum_eq (fun m => ⟪y m, x m⟫_ℂ)

@[simp] theorem norm_reflect (x : D.W) : ‖D.reflect x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), inner_reflect]

theorem reflect_add (x y : D.W) : D.reflect (x+y) = D.reflect x + D.reflect y := by
  ext i : 2
  simp only [reflect_apply, lp.coeFn_add, Pi.add_apply, ← map_add]
  congr 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (x (-i)) (y (-i)), Lp.coeFn_star (x (-i)),
    Lp.coeFn_star (y (-i)), Lp.coeFn_star (x (-i) + y (-i)),
    Lp.coeFn_add (star (x (-i))) (star (y (-i)))] with a h₁ h₂ h₃ h₄ h₅
  simp only [h₁, h₂, h₃, h₄, h₅, Pi.star_apply, Pi.add_apply, star_add]

theorem reflect_smul (c : ℂ) (x : D.W) : D.reflect (c • x) = conj c • D.reflect x := by
  ext i : 2
  simp only [reflect_apply, lp.coeFn_smul, Pi.smul_apply, ← map_smul]
  congr 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul c (x (-i)), Lp.coeFn_star (x (-i)),
    Lp.coeFn_star (c • x (-i)), Lp.coeFn_smul (conj c) (star (x (-i)))] with a h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul]

theorem reflect_Ω : D.reflect D.Ω = D.Ω := by
  ext i : 2
  rw [reflect_apply, Ω, lp.single_apply, lp.single_apply]
  by_cases hi : i = 0
  · subst i
    simp only [neg_zero, Pi.single_eq_same, koop_zero]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (Lp.const 2 D.μ (1:ℂ)), Lp.coeFn_const 2 D.μ (1:ℂ)] with y h h'
    simp [h, Pi.star_apply]
  rw [Pi.single_eq_of_ne (neg_ne_zero.mpr hi), Pi.single_eq_of_ne hi, star_zero_Lp, map_zero]

theorem reflect_twist (v : E^2) (x : D.W) :
    D.reflect (D.twist v 0 x) = D.twist v 0 (D.reflect x) := by
  ext i : 2
  simp only [reflect_apply, twist_apply, sub_zero, ← koop_star, koop_comp, zero_add, add_zero]

def right (X : D.W →L[ℂ] D.W) : D.W →L[ℂ] D.W :=
  LinearMap.mkContinuous
    { toFun := fun x => D.reflect (star X (D.reflect x))
      map_add' := by intro x y; rw [reflect_add, map_add, reflect_add]
      map_smul' := by intro c x; rw [reflect_smul, map_smul, reflect_smul, Complex.conj_conj]; rfl }
    ‖star X‖ fun x => by
      change ‖D.reflect (star X (D.reflect x))‖ ≤ _
      rw [norm_reflect]
      exact ((star X).le_opNorm _).trans (by rw [norm_reflect])

theorem right_apply (X : D.W →L[ℂ] D.W) (x : D.W) :
    D.right X x = D.reflect (star X (D.reflect x)) := rfl

theorem star_right (X : D.W →L[ℂ] D.W) : star (D.right X) = D.right (star X) := by
  ext1 x
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    right_apply, right_apply, star_star, ← D.inner_reflect _ y, reflect_reflect,
    ← D.inner_reflect x _, reflect_reflect, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem right_mul (X Y : D.W →L[ℂ] D.W) : D.right (X * Y) = D.right Y * D.right X := by
  ext1 x
  simp only [mul_apply_eq_comp, right_apply, star_mul, reflect_reflect]

end RieszBases.Suspension.Data
