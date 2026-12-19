module

public import RieszBases.Necessity.Suspension.Patch
public import RieszBases.Necessity.Suspension.Eigen

@[expose] public section

/-!
# Factoring the spectral projections through the invariant projections
-/

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {ι : Type*}

private theorem factor_of_range {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Q E : H →L[ℂ] H} (g : H →L[ℂ] H)
    (hQ : IsStarProjection Q) (hE : IsStarProjection E)
    (hg : ∀ x, E x = x → Q (g x) = g x)
    (hg' : ∀ x, Q x = x → E (star g x) = star g x ∧ g (star g x) = x) :
    Q = g * E * star g := by
  let T := g * E * star g
  have ht : star T = T := by
    unfold T
    rw [star_mul,star_mul,star_star,hE.isSelfAdjoint.star_eq,mul_assoc]
  have h₁ : T * Q = Q := by
    refine ContinuousLinearMap.ext fun x => ?_
    change g (E (star g (Q x))) = Q x
    obtain ⟨a,b⟩ := hg' (Q x) (Kato.apply_apply hQ x)
    rw [a,b]
  have h₂ : Q * T = T := by
    refine ContinuousLinearMap.ext fun x => ?_
    exact hg _ (Kato.apply_apply hE (star g x))
  have h₃ := congrArg star h₂
  rw [star_mul,ht,hQ.isSelfAdjoint.star_eq,h₁] at h₃
  exact h₃

namespace Data

variable (D : Data n)

theorem entries_iff (v : ι → E^2) (c : ι → ℂ) (x : D.W) :
    (∀ i, D.twist (v i) 0 x = c i • x) ↔ ∀ m : Tail n, D.Eigen v c (x m) := by
  constructor
  · intro h m i
    have he : D.koop (v i) 0 (x m) = c i • x m := by
      have hh := congrArg (fun y : D.W => y m) (h i)
      change D.twist (v i) 0 x m = (c i • x) m at hh
      rw [twist_apply,sub_zero,lp.coeFn_smul,Pi.smul_apply] at hh
      exact hh
    have h₁ := D.coeFn_koop (v i) 0 (x m)
    rw [he] at h₁
    exact h₁.symm.trans (Lp.coeFn_smul _ _)
  · intro h i
    refine lp.ext (funext fun m => ?_)
    rw [twist_apply,sub_zero,lp.coeFn_smul,Pi.smul_apply]
    refine Lp.ext ?_
    filter_upwards [D.coeFn_koop (v i) 0 (x m), h m i, Lp.coeFn_smul (c i) (x m)]
      with y h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)

def left (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) : D.W →L[ℂ] D.W :=
  lpTwist (Equiv.refl _) (fun _ => mulL2 D.μ g hm 1 hb)
    (fun _ x => Lp.norm_le_norm_of_ae_le (by
      filter_upwards [coeFn_mulL2 D.μ g hm 1 hb x] with y hy
      rw [hy,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb y)))

theorem coeFn_left (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1)
    (x : D.W) (m : Tail n) :
    (D.left g hm hb x m : D.Y → ℂ) =ᵐ[D.μ] fun y => g y * x m y :=
  coeFn_mulL2 _ _ _ _ _ _

theorem norm_left_le (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) :
    ‖D.left g hm hb‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine lp.norm_mono (by norm_num) fun m => Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [D.coeFn_left g hm hb x m] with y h
  rw [h,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _)

theorem star_left (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) :
    star (D.left g hm hb) =
      D.left (star ∘ g) (continuous_star.measurable.comp hm) (fun y => by simpa using hb y) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint,adjoint_inner_right,lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun m => ?_
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [D.coeFn_left g hm hb y m,
    D.coeFn_left (star ∘ g) (continuous_star.measurable.comp hm)
      (fun z => by simpa using hb z) x m] with z h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply,RCLike.inner_apply,map_mul,Function.comp_apply, Complex.star_def]
  ring

theorem coeFn_star_left (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1)
    (x : D.W) (m : Tail n) :
    (star (D.left g hm hb) x m : D.Y → ℂ) =ᵐ[D.μ] fun y => conj (g y) * x m y := by
  rw [D.star_left]
  exact D.coeFn_left _ _ _ _ _

namespace Patch

variable {D} {v : ι → E^2} {c : ι → ℂ} (P : D.Patch v c)

def op : D.W →L[ℂ] D.W := D.left P.g P.meas P.bound

theorem norm_op : ‖P.op‖ ≤ 1 := D.norm_left_le _ _ _

theorem coeFn_op (x : D.W) (m : Tail n) :
    (P.op x m : D.Y → ℂ) =ᵐ[D.μ] fun y => P.g y * x m y :=
  D.coeFn_left _ _ _ _ _

theorem coeFn_star_op (x : D.W) (m : Tail n) :
    (star P.op x m : D.Y → ℂ) =ᵐ[D.μ] fun y => conj (P.g y) * x m y :=
  D.coeFn_star_left _ _ _ _ _

theorem eigen_op {x : D.W} (hx : ∀ m, D.Eigen v 1 (x m)) :
    ∀ m, D.Eigen v c (P.op x m) := by
  intro m i
  filter_upwards [P.eigen i,hx m i,P.coeFn_op x m,
    (D.measurePreserving_act (v i) 0).quasiMeasurePreserving.ae_eq_comp (P.coeFn_op x m)]
    with y a b d e
  simp only [Function.comp_apply] at e
  rw [e,a,b,d,Pi.one_apply,one_mul,mul_assoc]

theorem eigen_star_op (hc : ∀ i, ‖c i‖ = 1) {x : D.W} (hx : ∀ m, D.Eigen v c (x m)) :
    ∀ m, D.Eigen v 1 (star P.op x m) := by
  intro m i
  filter_upwards [P.eigen i,hx m i,P.coeFn_star_op x m,
    (D.measurePreserving_act (v i) 0).quasiMeasurePreserving.ae_eq_comp (P.coeFn_star_op x m)]
    with y a b d e
  simp only [Function.comp_apply] at e
  rw [e,a,b,d,Pi.one_apply,one_mul,map_mul]
  have he : conj (c i) * c i = 1 := by rw [Complex.conj_mul',hc]; simp
  linear_combination (conj (P.g y) * x m y) * he

theorem op_star_op {x : D.W} (hx : ∀ m, D.Eigen v c (x m)) :
    P.op (star P.op x) = x := by
  refine lp.ext (funext fun m => Lp.ext ?_)
  filter_upwards [P.coeFn_op (star P.op x) m,P.coeFn_star_op x m,P.maximal _ (hx m)]
    with y h₁ h₂ h₃
  rw [h₁,h₂]
  rcases P.unit y with h | h
  · rw [h₃ h,mul_zero,mul_zero]
  · have he : P.g y * conj (P.g y) = 1 := by rw [Complex.mul_conj',h]; simp
    rw [← mul_assoc,he,one_mul]

theorem factor (hc : ∀ i, ‖c i‖ = 1) :
    D.cut (band n v c) = P.op * D.cut (band n v 1) * star P.op := by
  have he (d : ι → ℂ) (x : D.W) : D.cut (band n v d) x = x ↔ ∀ m, D.Eigen v d (x m) :=
    (D.band_iff _ _ _).trans (D.entries_iff _ _ _)
  refine factor_of_range P.op (D.isStarProjection_cut (closed_band _ _).measurableSet)
    (D.isStarProjection_cut (closed_band _ _).measurableSet) ?_ ?_
  · intro x hx
    exact (he _ _).2 (P.eigen_op ((he _ _).1 hx))
  · intro x hx
    have h := (he _ _).1 hx
    exact ⟨(he _ _).2 (P.eigen_star_op hc h),P.op_star_op h⟩

end Patch

end Data

end RieszBases.Suspension
