module

public import RieszBases.Necessity.Cutoff.Regular
public import RieszBases.Necessity.Suspension.Eigen

@[expose] public section

/-!
# The first-coordinate translations normalize the finite algebra
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (D : Data n)

theorem shift_neg (v : E^2) : D.twist v 0 * D.twist (-v) 0 = 1 :=
  (D.twist_mul _ _ _ _).trans ((congrArg₂ D.twist (add_neg_cancel v) (zero_add _)).trans
    D.twist_zero)

theorem neg_shift (v : E^2) : D.twist (-v) 0 * D.twist v 0 = 1 :=
  (D.twist_mul _ _ _ _).trans ((congrArg₂ D.twist (neg_add_cancel v) (zero_add _)).trans
    D.twist_zero)

def translate (v : E^2) : D.W ≃ₗᵢ[ℂ] D.W where
  toLinearMap := (D.twist v 0).toLinearMap
  invFun := D.twist (-v) 0
  left_inv x := congrArg (fun T : D.W →L[ℂ] D.W => T x) (D.neg_shift v)
  right_inv x := congrArg (fun T : D.W →L[ℂ] D.W => T x) (D.shift_neg v)
  norm_map' := D.norm_twist v 0

def autom (v : E^2) : (D.W →L[ℂ] D.W) ≃⋆ₐ[ℂ] (D.W →L[ℂ] D.W) :=
  (D.translate v).conjStarAlgEquiv

theorem autom_apply (v : E^2) (T : D.W →L[ℂ] D.W) (x : D.W) :
    D.autom v T x = D.twist v 0 (T (D.twist (-v) 0 x)) := rfl

theorem autom_symm (v : E^2) (T : D.W →L[ℂ] D.W) :
    (D.autom v).symm T = D.autom (-v) T := by
  ext1 x
  exact congrArg (fun u => D.twist (-v) 0 (T (D.twist u 0 x))) (neg_neg v).symm

theorem autom_elem (v : E^2) {T : D.W →L[ℂ] D.W} (h : D.Elem T) :
    D.Elem (D.autom v T) := by
  cases h with
  | tail m =>
    have he : D.autom v (D.twist 0 m) = D.twist 0 m := by
      change D.twist v 0 * D.twist 0 m * D.twist (-v) 0 = _
      rw [D.twist_mul, D.twist_mul]
      simp only [zero_add, add_zero, add_neg_cancel]
    rw [he]; exact .tail m
  | coeff g hg hb =>
    have hm := hg.comp (D.measurePreserving_act v 0).measurable
    have he : D.autom v (D.left g hg hb) = D.left _ hm (fun y => hb _) := by
      ext x i : 3
      rw [autom_apply, twist_apply, sub_zero]
      refine Lp.ext ?_
      filter_upwards [D.coeFn_koop v 0 (D.left g hg hb (D.twist (-v) 0 x) i),
        D.coeFn_left _ hm (fun y => hb _) x i,
        (D.measurePreserving_act v 0).quasiMeasurePreserving.ae_eq_comp
          (D.coeFn_left g hg hb (D.twist (-v) 0 x) i),
        (D.measurePreserving_act v 0).quasiMeasurePreserving.ae_eq_comp
          (D.coeFn_koop (-v) 0 (x i))] with y a b c e
      simp only [Function.comp_apply, twist_apply, sub_zero] at a b c e
      rw [a,b,c,e,← act_add,add_neg_cancel,zero_add,act_zero]
    rw [he]; exact .coeff _ _ _


theorem autom_right (v : E^2) (T : D.W →L[ℂ] D.W) :
    D.autom v (D.right T) = D.right (D.autom v T) := by
  ext1 x
  have h : D.autom v (star T) = star (D.autom v T) := (D.autom v).map_star' T
  refine Eq.trans ?_ (congrArg (fun U : D.W →L[ℂ] D.W =>
    D.reflect (U (D.reflect x))) h)
  change D.autom v (D.right T) x = D.reflect (D.autom v (star T) (D.reflect x))
  simp only [autom_apply, right_apply, reflect_twist]

theorem autom_mem (v : E^2) {T : D.W →L[ℂ] D.W} (h : T ∈ D.algebra) :
    D.autom v T ∈ D.algebra := by
  rw [mem_algebra]
  intro X hx
  have he := D.mem_algebra.mp h _ (D.autom_elem (-v) hx)
  rw [← autom_right, ← autom_symm] at he
  have hh := congrArg (D.autom v) he
  simpa only [map_mul, StarAlgEquiv.apply_symm_apply] using hh

def action (v : E^2) : D.algebra ≃⋆ₐ[ℂ] D.algebra where
  toFun x := ⟨D.autom v x, D.autom_mem _ x.property⟩
  invFun x := ⟨(D.autom v).symm x, by rw [D.autom_symm]; exact D.autom_mem _ x.property⟩
  left_inv x := Subtype.ext ((D.autom v).symm_apply_apply _)
  right_inv x := Subtype.ext ((D.autom v).apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul (D.autom v) _ _)
  map_add' x y := Subtype.ext (map_add (D.autom v) _ _)
  map_smul' c x := Subtype.ext (map_smul (D.autom v) c (x : D.W →L[ℂ] D.W))
  map_star' x := Subtype.ext (map_star (D.autom v) _)

theorem vec_action (v : E^2) (x : D.algebra) :
    D.finite.vec (D.action v x) = D.twist v 0 (D.finite.vec x) := by
  exact congrArg (fun z => D.twist v 0 ((x : D.W →L[ℂ] D.W) z)) (D.twist_zero_Ω (-v))

theorem action_norm_le (v : E^2) (x : D.algebra) : ‖D.action v x‖ ≤ ‖x‖ := by
  change ‖D.autom v x‖ ≤ ‖x‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  exact (D.norm_twist v 0 _).le.trans (((x : D.W →L[ℂ] D.W).le_opNorm
    (D.twist (-v) 0 y)).trans (mul_le_mul_of_nonneg_left (D.norm_twist _ _ y).le (norm_nonneg _)))

theorem action_eq_iff (v : E^2) (x : D.algebra) :
    D.action v x = x ↔ D.twist v 0 (D.finite.vec x) = D.finite.vec x := by
  exact ⟨fun h => (D.vec_action v x).symm.trans (congrArg D.finite.vec h),
    fun h => D.finite_faithful ((D.vec_action v x).trans h)⟩

private theorem commute_iff_conj {R : Type*} [Monoid R] (u v x : R) (hu : u*v = 1) (hv : v*u = 1) :
    Commute u x ↔ u*x*v = x := by
  constructor
  · intro h
    rw [h.eq, mul_assoc, hu, mul_one]
  intro h
  have hh := congrArg (fun t => t * u) h
  rwa [mul_assoc, hv, mul_one] at hh

theorem commute_action_iff (v : E^2) (x : D.algebra) :
    Commute (D.twist v 0) (x : D.W →L[ℂ] D.W) ↔ D.action v x = x := by
  exact (commute_iff_conj _ _ (x : D.W →L[ℂ] D.W) (D.shift_neg v)
    (D.neg_shift v)).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end RieszBases.Suspension.Data
