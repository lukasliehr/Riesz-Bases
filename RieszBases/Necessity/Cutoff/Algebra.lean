module

public import RieszBases.Necessity.Cutoff.Reflection
public import RieszBases.Necessity.Suspension.Factor
public import RieszBases.Necessity.Suspension.Vacuum

@[expose] public section

/-!
# The tracial algebra of the suspension

The left algebra is the commutant of the elementary right shifts and
right coefficient multipliers.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (D : Data n)

theorem right_twist_apply (m : Tail n) (x : D.W) (i : Tail n) :
    D.right (D.twist 0 m) x i = x (i-m) := by
  rw [right_apply, star_twist, reflect_apply, twist_apply, reflect_apply, ← koop_star,
    ← koop_star, star_star, koop_comp, koop_comp]
  simp only [neg_zero, zero_add]
  rw [show i + -m + (-i - -m) = 0 by abel, show -(-i - -m) = i-m by abel, koop_zero]

theorem right_left_apply (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1)
    (x : D.W) (i : Tail n) :
    (D.right (D.left g hm hb) x i : D.Y → ℂ) =ᵐ[D.μ]
      fun y => g (D.act 0 i y) * x i y := by
  rw [right_apply, reflect_apply]
  have he := (D.measurePreserving_act 0 i).quasiMeasurePreserving
  filter_upwards [D.coeFn_koop 0 i (star (star (D.left g hm hb) (D.reflect x) (-i))),
    he.ae_eq_comp (Lp.coeFn_star (star (D.left g hm hb) (D.reflect x) (-i))),
    he.ae_eq_comp (D.coeFn_star_left g hm hb (D.reflect x) (-i)),
    he.ae_eq_comp (show (D.reflect x (-i) : D.Y → ℂ) =ᵐ[D.μ]
      fun y => star (x i (D.act 0 (-i) y)) by
      rw [reflect_apply, neg_neg]
      exact (D.coeFn_koop _ _ _).trans
        ((D.measurePreserving_act _ _).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star _)))]
    with y a b c e
  simp only [Function.comp_apply, Pi.star_apply] at b c e
  rw [a, b, c, e, ← act_add, zero_add, add_neg_cancel, act_zero, star_mul, star_star,
    Complex.star_def, Complex.conj_conj, mul_comm]


theorem right_twist_Ω (m : Tail n) : D.right (D.twist 0 m) D.Ω = D.twist 0 m D.Ω := by
  ext i : 2
  rw [right_twist_apply, twist_Ω, Ω, lp.single_apply, lp.single_apply]
  by_cases h : i = m
  · simp [h]
  rw [Pi.single_eq_of_ne (sub_ne_zero.mpr h), Pi.single_eq_of_ne h]

theorem right_left_Ω (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) :
    D.right (D.left g hm hb) D.Ω = D.left g hm hb D.Ω := by
  ext i : 2
  refine Lp.ext ?_
  by_cases hi : i = 0
  · subst i
    simpa only [D.act_zero] using (D.right_left_apply g hm hb D.Ω 0).trans
      ((by simp [D.act_zero] : (fun y => g (D.act 0 0 y) * D.Ω 0 y) =ᵐ[D.μ]
        fun y => g y * D.Ω 0 y).trans (D.coeFn_left _ _ _ _ _).symm)
  have he : D.Ω i = 0 := by rw [Ω, lp.single_apply, Pi.single_eq_of_ne hi]
  filter_upwards [D.right_left_apply g hm hb D.Ω i, D.coeFn_left g hm hb D.Ω i,
    Lp.coeFn_zero ℂ 2 D.μ] with y h h' hz
  simp only [h, h', he, hz, Pi.zero_apply, mul_zero]

inductive Elem : (D.W →L[ℂ] D.W) → Prop
  | coeff (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) : Elem (D.left g hm hb)
  | tail (m : Tail n) : Elem (D.twist 0 m)

theorem elem_star {X : D.W →L[ℂ] D.W} (h : D.Elem X) : D.Elem (star X) := by
  cases h with
  | coeff => rw [star_left]; exact .coeff _ _ _
  | tail => rw [star_twist, neg_zero]; exact .tail _

theorem elem_right_Ω {X : D.W →L[ℂ] D.W} (h : D.Elem X) : D.right X D.Ω = X D.Ω := by
  cases h with
  | coeff => exact D.right_left_Ω _ _ _
  | tail => exact D.right_twist_Ω _

theorem elem_commute {X Y : D.W →L[ℂ] D.W} (hx : D.Elem X) (hy : D.Elem Y) :
    D.right X * Y = Y * D.right X := by
  ext z i : 3
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  cases hx with
  | tail m =>
    cases hy with
    | tail k =>
      rw [right_twist_apply, twist_apply, twist_apply, right_twist_apply,
        show i-m-k = i-k-m by abel]
    | coeff g hg hg' =>
      rw [right_twist_apply]
      change mulL2 D.μ g hg 1 hg' (z (i-m)) = mulL2 D.μ g hg 1 hg'
        (D.right (D.twist 0 m) z i)
      rw [right_twist_apply]
  | coeff f hf hf' =>
    cases hy with
    | coeff g hg hg' =>
      refine Lp.ext ?_
      filter_upwards [D.right_left_apply f hf hf' (D.left g hg hg' z) i,
        D.coeFn_left g hg hg' z i,
        D.coeFn_left g hg hg' (D.right (D.left f hf hf') z) i,
        D.right_left_apply f hf hf' z i] with y a b c e
      rw [a,b,c,e,mul_left_comm]
    | tail k =>
      refine Lp.ext ?_
      filter_upwards [D.right_left_apply f hf hf' (D.twist 0 k z) i,
        D.coeFn_koop 0 k (z (i-k)),
        D.coeFn_koop 0 k (D.right (D.left f hf hf') z (i-k)),
        (D.measurePreserving_act 0 k).quasiMeasurePreserving.ae_eq_comp
          (D.right_left_apply f hf hf' z (i-k))] with y a b c e
      simp only [Function.comp_apply] at e
      rw [a, twist_apply, twist_apply, b, c, e, ← act_add, zero_add, add_sub_cancel]

def algebra : StarSubalgebra ℂ (D.W →L[ℂ] D.W) :=
  StarSubalgebra.centralizer ℂ (D.right '' {X | D.Elem X})

theorem mem_algebra {Y : D.W →L[ℂ] D.W} :
    Y ∈ D.algebra ↔ ∀ X, D.Elem X → D.right X * Y = Y * D.right X := by
  rw [algebra, StarSubalgebra.mem_centralizer_iff]
  constructor
  · exact fun h X hx => (h _ ⟨X, hx, rfl⟩).1
  rintro h _ ⟨X, hx, rfl⟩
  rw [star_right]
  exact ⟨h _ hx, h _ (D.elem_star hx)⟩

theorem elem_mem {X : D.W →L[ℂ] D.W} (h : D.Elem X) : X ∈ D.algebra :=
  D.mem_algebra.mpr fun _ hy => D.elem_commute hy h


theorem left_twist_Ω (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) (m : Tail n) :
    (D.left g hm hb * D.twist 0 m) D.Ω =
      lp.single 2 m (mulL2 D.μ g hm 1 hb (Lp.const 2 D.μ 1)) := by
  rw [mul_apply_eq_comp, twist_Ω, left, lpTwist_single]
  rfl

theorem total {w : D.W}
    (h : ∀ (g : D.Y → ℂ) (hm : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) (m : Tail n),
      ⟪w, (D.left g hm hb * D.twist 0 m) D.Ω⟫_ℂ = 0) : w = 0 := by
  ext m : 2
  let f := w m
  let g (y : D.Y) := f y / ↑(‖f y‖ + 1)
  have hm : Measurable g := by
    have hu := (Lp.stronglyMeasurable f).measurable
    unfold g
    fun_prop
  have hb (y : D.Y) : ‖g y‖ ≤ 1 := by
    unfold g
    rw [norm_div, Complex.norm_of_nonneg (by positivity : 0 ≤ ‖f y‖ + 1),
      div_le_one (by positivity)]
    linarith
  let v := mulL2 D.μ g hm 1 hb (Lp.const 2 D.μ 1)
  have he := h g hm hb m
  rw [left_twist_Ω, lp.inner_single_right, L2.inner_def] at he
  let F (y : D.Y) := (⟪f y, v y⟫_ℂ).re
  have hi : Integrable F D.μ := (L2.integrable_inner (𝕜 := ℂ) f v).re
  have he' : (∫ y, F y ∂ D.μ) = 0 := by
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ) f v)).trans (congrArg Complex.re he)
  have hf : ∀ᵐ y ∂D.μ, F y = ‖f y‖ ^ 2 / (‖f y‖ + 1) := by
    filter_upwards [coeFn_mulL2 D.μ g hm 1 hb (Lp.const 2 D.μ 1),
      Lp.coeFn_const 2 D.μ (1:ℂ)] with y h₁ h₂
    unfold F v
    rw [h₁, h₂, Function.const_apply, mul_one, RCLike.inner_apply]
    change (g y * conj (f y)).re = _
    unfold g
    rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hpos : 0 ≤ᵐ[D.μ] F := by
    filter_upwards [hf] with y hy
    rw [Pi.zero_apply, hy]
    positivity
  have hz := (integral_eq_zero_iff_of_nonneg_ae hpos hi).mp he'
  change f = 0
  refine Lp.ext ?_
  filter_upwards [hf, hz, Lp.coeFn_zero ℂ 2 D.μ] with y hy hy' hy''
  rw [hy, Pi.zero_apply] at hy'
  rw [hy'', Pi.zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp hy').resolve_right (by positivity)))


theorem right_pair_Ω {X Y : D.W →L[ℂ] D.W} (hx : D.Elem X) (hy : D.Elem Y) :
    D.right (X * Y) D.Ω = (X * Y) D.Ω := by
  rw [right_mul, mul_apply_eq_comp, elem_right_Ω _ hx, ← mul_apply_eq_comp, D.elem_commute hy hx,
    mul_apply_eq_comp, D.elem_right_Ω hy, mul_apply_eq_comp]

theorem star_right_Ω (X : D.W →L[ℂ] D.W) :
    star (D.right X) D.Ω = D.reflect (X D.Ω) := by
  rw [D.star_right, right_apply, D.reflect_Ω, star_star X]

theorem star_Ω_test {T X : D.W →L[ℂ] D.W} (he : T (X D.Ω) = D.right X (T D.Ω)) :
    ⟪star T D.Ω, X D.Ω⟫_ℂ = ⟪D.reflect (T D.Ω), X D.Ω⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, he,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    D.star_right_Ω X]
  exact (congrArg (fun z => ⟪D.reflect (X D.Ω), z⟫_ℂ) (D.reflect_reflect (T D.Ω))).symm.trans
    (D.inner_reflect (X D.Ω) (D.reflect (T D.Ω)))

theorem star_Ω {T : D.W →L[ℂ] D.W} (hT : T ∈ D.algebra) :
    star T D.Ω = D.reflect (T D.Ω) := by
  apply sub_eq_zero.mp
  apply D.total
  intro g hm hb i
  let X := D.left g hm hb
  let Y := D.twist 0 i
  have hx : D.Elem X := .coeff _ _ _
  have hy : D.Elem Y := .tail _
  have he : T ((X * Y) D.Ω) = D.right (X * Y) (T D.Ω) := by
    conv_lhs => rw [← D.right_pair_Ω hx hy]
    have cY : Commute (D.right Y) T := D.mem_algebra.mp hT _ hy
    have cX : Commute (D.right X) T := D.mem_algebra.mp hT _ hx
    rw [right_mul]
    exact congrArg (fun Z : D.W →L[ℂ] D.W => Z D.Ω) (cY.mul_left cX).eq.symm
  rw [inner_sub_left]
  exact sub_eq_zero.mpr (D.star_Ω_test he)

theorem right_Ω {T : D.W →L[ℂ] D.W} (hT : T ∈ D.algebra) : D.right T D.Ω = T D.Ω := by
  rw [right_apply, reflect_Ω, D.star_Ω hT, reflect_reflect]

theorem right_mul_Ω {T U : D.W →L[ℂ] D.W} (hT : T ∈ D.algebra) (hU : U ∈ D.algebra) :
    D.right T (U D.Ω) = U (T D.Ω) := by
  rw [right_apply, ← D.star_Ω hU, ← mul_apply_eq_comp,
    ← star_mul, D.star_Ω (mul_mem hU hT), reflect_reflect, mul_apply_eq_comp]

theorem vacuum_trace {T U : D.W →L[ℂ] D.W} (hT : T ∈ D.algebra) (hU : U ∈ D.algebra) :
    ⟪D.Ω, T (U D.Ω)⟫_ℂ = ⟪D.Ω, U (T D.Ω)⟫_ℂ := by
  rw [← D.right_mul_Ω hU hT, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, star_right, D.right_Ω (star_mem hU),
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

end RieszBases.Suspension.Data
