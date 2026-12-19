module

public import Mathlib

@[expose] public section

/-!
# A circle estimate for the cutoff in Proposition 10.1

For a Hilbert-valued pairing p with ‖p(x,y)‖ ≤ q(x)q(y) and ‖p(x,x)‖ = q(x)²,
the nonnegative-frequency part Z of a polynomial F satisfies
∫ q(Z)⁴ ≤ 4 ∫ q(F)⁴. The mixed products of Z and F-Z lie on opposite
sides of frequency zero. This argument needs no singular integral theorem.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace RieszBases.CircleCut

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

local notation "μ₀" => (AddCircle.haarAddCircle (T := (1 : ℝ)))

/-- Finite Fourier support in a specified set. -/
inductive Band (s : ℤ → Prop) : (UnitAddCircle → X) → Prop
  | zero : Band s (fun _ => 0)
  | add {f g} : Band s f → Band s g → Band s (fun t => f t + g t)
  | mode {n : ℤ} (hn : s n) (x : X) : Band s (fun t => fourier n t • x)

theorem Band.continuous {s : ℤ → Prop} {f : UnitAddCircle → X} (h : Band s f) :
    Continuous f := by
  induction h with
  | zero => exact continuous_const
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | @mode n _ _ => exact (fourier n).continuous.smul continuous_const

theorem Band.sum {s : ℤ → Prop} (I : Finset ℤ) (hs : ∀ n ∈ I, s n) (x : ℤ → X) :
    Band s (fun t => ∑ n ∈ I, fourier n t • x n) := by
  induction I using Finset.induction_on with
  | empty => simpa using (Band.zero (s := s) (X := X))
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact .add (.mode (hs a (Finset.mem_insert_self _ _)) _)
      (ih fun n hn => hs n (Finset.mem_insert_of_mem hn))

private theorem circInt {f : UnitAddCircle → ℂ} (h : Continuous f) : Integrable f μ₀ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Band.orthogonal {s r : ℤ → Prop} {f g : UnitAddCircle → K}
    (hf : Band s f) (hg : Band r g) (hd : ∀ i j, s i → r j → i ≠ j) :
    ∫ t, ⟪f t, g t⟫_ℂ ∂μ₀ = 0 := by
  induction hf with
  | zero => simp
  | add hf₁ hf₂ ih₁ ih₂ =>
    simp_rw [inner_add_left]
    rw [integral_add (circInt (hf₁.continuous.inner hg.continuous))
      (circInt (hf₂.continuous.inner hg.continuous)), ih₁, ih₂, add_zero]
  | @mode i hi x =>
    have hc : Continuous (fun t : UnitAddCircle => fourier i t • x) :=
      (fourier i).continuous.smul continuous_const
    induction hg with
    | zero => simp
    | add hg₁ hg₂ ih₁ ih₂ =>
      simp_rw [inner_add_right]
      rw [integral_add (circInt (hc.inner hg₁.continuous)) (circInt (hc.inner hg₂.continuous)),
        ih₁, ih₂, add_zero]
    | @mode j hj y =>
      have hn : -i + j ≠ 0 := by have := hd _ _ hi hj; omega
      simp_rw [inner_smul_left, inner_smul_right, ← mul_assoc, ← fourier_neg, ← fourier_add]
      rw [integral_mul_const, integral_eq_zero_of_add_right_eq_neg
        (μ := μ₀) (fourier_add_half_inv_index hn (by norm_num : (0 : ℝ) < 1)), zero_mul]

/-- The properties of the bracket needed for `Pairing.circle_bound`. -/
structure Pairing (X K : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  op : X → X → K
  addL : ∀ a b c, op (a + b) c = op a c + op b c
  addR : ∀ a b c, op a (b + c) = op a b + op a c
  scalar : ∀ (a b : ℂ) x y, op (a • x) (b • y) = (a * conj b) • op x y
  estimate : ∀ x y, ‖op x y‖ ^ 2 ≤ ‖op x x‖ * ‖op y y‖

variable (p : Pairing X K)

theorem Band.pair {s r u : ℤ → Prop} {f g : UnitAddCircle → X}
    (hf : Band s f) (hg : Band r g) (hu : ∀ i j, s i → r j → u (i - j)) :
    Band u (fun t => p.op (f t) (g t)) := by
  induction hf with
  | zero =>
    have hz : ∀ x, p.op 0 x = 0 := fun x => by simpa using p.scalar 0 1 (0 : X) x
    simp_rw [hz]
    exact .zero
  | add _ _ ih₁ ih₂ =>
    simp_rw [p.addL]
    exact .add ih₁ ih₂
  | @mode i hi x =>
    induction hg with
    | zero =>
      have hz : ∀ x, p.op x 0 = 0 := fun x => by simpa using p.scalar 1 0 x (0 : X)
      simp_rw [hz]
      exact .zero
    | add _ _ ih₁ ih₂ =>
      simp_rw [p.addR]
      exact .add ih₁ ih₂
    | @mode j hj y =>
      simp_rw [p.scalar, ← fourier_neg, ← fourier_add, ← sub_eq_add_neg]
      exact .mode (hu i j hi hj) (p.op x y)

private theorem norm_three (a b c : K) :
    ‖a‖ ^ 2 ≤ ‖a+b‖ ^ 2 + ‖a+c‖ ^ 2 + 2 * RCLike.re ⟪b,c⟫_ℂ := by
  have hn := sq_nonneg ‖a+b+c‖
  rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), inner_add_left, map_add] at hn
  rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ)]
  linarith

theorem Pairing.pointwise (z w : X) :
    ‖p.op z z‖ ^ 2 ≤ 4 * ‖p.op (z+w) (z+w)‖ ^ 2 +
      4 * RCLike.re ⟪p.op z w, p.op w z⟫_ℂ := by
  have h := norm_three (p.op z z) (p.op z w) (p.op w z)
  rw [← p.addR, ← p.addL] at h
  nlinarith only [h, p.estimate z (z+w), p.estimate (z+w) z,
    sq_nonneg (‖p.op z z‖ - 2 * ‖p.op (z+w) (z+w)‖)]

private theorem integrate_bound {a b : UnitAddCircle → ℝ} {g : UnitAddCircle → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hg : Integrable g μ₀) (h0 : ∫ t, g t ∂μ₀ = 0)
    (h : ∀ t, a t ≤ 4 * b t + 4 * RCLike.re (g t)) :
    ∫ t, a t ∂μ₀ ≤ 4 * ∫ t, b t ∂μ₀ := by
  have ha' := ha.integrable_of_hasCompactSupport (μ := μ₀) (HasCompactSupport.of_compactSpace _)
  have hb' : Integrable (fun t => 4 * b t) μ₀ :=
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have hg' : Integrable (fun t => 4 * RCLike.re (g t)) μ₀ := hg.re.const_mul _
  have he : ∫ t, a t ∂μ₀ ≤ ∫ t, 4 * b t + 4 * RCLike.re (g t) ∂μ₀ :=
    integral_mono ha' (hb'.add hg') h
  rw [integral_add hb' hg', integral_const_mul, integral_const_mul, integral_re hg, h0,
    map_zero, mul_zero, add_zero] at he
  exact he

/-- Nonnegative frequency truncation has norm at most √2 in the fourth
power norm from the pairing. Both polynomials may be zero. -/
theorem Pairing.circle_bound {z w : UnitAddCircle → X}
    (hz : Band (fun i => 0 ≤ i) z) (hw : Band (fun i => i < 0) w) :
    ∫ t, ‖p.op (z t) (z t)‖ ^ 2 ∂μ₀ ≤
      4 * ∫ t, ‖p.op (z t + w t) (z t + w t)‖ ^ 2 ∂μ₀ := by
  have hpos := Band.pair p (u := fun i => 0 < i) hz hw fun _ _ hi hj => sub_pos.mpr (hj.trans_le hi)
  have hneg := Band.pair p (u := fun i => i < 0) hw hz fun _ _ hi hj => sub_neg.mpr (hi.trans_le hj)
  have ho := hpos.orthogonal hneg fun _ _ hi hj => (hj.trans hi).ne'
  have hi := circInt (hpos.continuous.inner hneg.continuous)
  have hz' : Band (fun _ => True) (fun t => p.op (z t) (z t)) :=
    Band.pair p hz hz fun _ _ _ _ => trivial
  have hf : Continuous (fun t => p.op (z t + w t) (z t + w t)) := by
    simp_rw [p.addL, p.addR]
    have hw' := Band.pair p (u := fun _ => True) hw hw fun _ _ _ _ => trivial
    exact (hz'.continuous.add hpos.continuous).add (hneg.continuous.add hw'.continuous)
  exact integrate_bound (a := fun t => ‖p.op (z t) (z t)‖ ^ 2)
    (b := fun t => ‖p.op (z t + w t) (z t + w t)‖ ^ 2)
    (g := fun t => ⟪p.op (z t) (w t), p.op (w t) (z t)⟫_ℂ)
    (hz'.continuous.norm.pow 2) (hf.norm.pow 2) hi ho fun t => p.pointwise (z t) (w t)

end RieszBases.CircleCut
