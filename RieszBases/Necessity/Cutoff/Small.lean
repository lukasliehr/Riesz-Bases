module

public import RieszBases.Toolkit.ExchangeDefects

@[expose] public section

/-!
# The norm-closed ideal used for the exchange

Smallness is defined through the action on the individual columns of a
contractive row. Only the operator on the right of a product needs to
belong to the algebra.
-/

open Filter Topology Finset
open scoped InnerProductSpace

noncomputable section

namespace RieszBases.Cancellation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable {M : StarSubalgebra ℂ (H →L[ℂ] H)} {Ω : H}
  {X Y : H →L[ℂ] H} {S : ℕ → H →L[ℂ] H}

theorem RowBound.norm_le (h : RowBound S) (n : ℕ) : ‖S n‖ ≤ 1 := by
  rw [← norm_star]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (single_le_sum (f := fun i => ‖star (S i) x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_self n))).trans (h x _)

theorem RowBound.apply_le (h : RowBound S) (n : ℕ) (x : H) : ‖S n x‖ ≤ ‖x‖ :=
  ((S n).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (h.norm_le n))

theorem RowBound.mul_left (h : RowBound S) (hX : ‖X‖ ≤ 1) :
    RowBound (fun n => X * S n) := by
  intro x N
  simp only [star_mul, mul_apply_eq_comp]
  refine (h (star X x) N).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  refine ((star X).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rwa [norm_star]

theorem Small.zero : Small M Ω 0 := by
  intro S _ _
  simp

theorem Small.add (hx : Small M Ω X) (hy : Small M Ω Y) : Small M Ω (X+Y) := by
  intro S hm hs
  simpa using (hx S hm hs).add (hy S hm hs)

theorem Small.sub (hx : Small M Ω X) (hy : Small M Ω Y) : Small M Ω (X-Y) := by
  intro S hm hs
  simpa using (hx S hm hs).sub (hy S hm hs)

theorem Small.smul (hx : Small M Ω X) (c : ℂ) : Small M Ω (c • X) := by
  intro S hm hs
  simpa using (hx S hm hs).const_smul c

theorem Small.sum {ι : Type*} (I : Finset ι) {x : ι → Op}
    (h : ∀ i ∈ I, Small M Ω (x i)) : Small M Ω (∑ i ∈ I, x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Small.zero (M := M) (Ω := Ω))
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Small.mul_left (hx : Small M Ω X) (Y : Op) : Small M Ω (Y * X) := by
  intro S hm hs
  simpa [Function.comp_def, mul_apply_eq_comp] using (Y.continuous.tendsto 0).comp (hx S hm hs)

theorem Small.mul_right (hx : Small M Ω X) (hy : Y ∈ M) : Small M Ω (X * Y) := by
  by_cases hz : Y = 0
  · rw [hz, mul_zero]; exact Small.zero
  let c := (‖Y‖:ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have he : ‖c⁻¹ • Y‖ ≤ 1 := by
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hc), mul_one]
    exact (Complex.norm_of_nonneg (norm_nonneg Y)).symm.le
  intro S hm hs
  have ht := hx (fun n => (c⁻¹ • Y) * S n) (fun n => mul_mem (M.smul_mem hy c⁻¹) (hm n)) (hs.mul_left he)
  simpa [mul_apply_eq_comp, smul_inv_smul₀ hc] using ht.const_smul c

theorem Small.of_mem_closure {U : Set (Op)} (h : ∀ Y ∈ U, Small M Ω Y)
    (hx : X ∈ closure U) : Small M Ω X := by
  intro S hm hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε/2 / (‖Ω‖+1)) (by positivity)
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hxy
  filter_upwards [Metric.tendsto_nhds.mp (h Y hy S hm hs) (ε/2) (by linarith)] with n hn
  rw [dist_zero_right] at hn ⊢
  have he : ‖X (S n Ω) - Y (S n Ω)‖ ≤ ‖X-Y‖ * ‖Ω‖ :=
    ((X-Y).le_opNorm (S n Ω)).trans (mul_le_mul_of_nonneg_left (hs.apply_le _ _) (norm_nonneg _))
  exact (norm_le_norm_sub_add _ (Y (S n Ω))).trans_lt (by linarith [norm_nonneg (X-Y)])

theorem isClosed_small (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) :
    IsClosed {X | Small M Ω X} :=
  closure_subset_iff_isClosed.mp fun _ hx => Small.of_mem_closure (M := M) (Ω := Ω) (U := {X | Small M Ω X}) (fun _ h => h) hx

theorem Small.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Op}
    (hf : ∀ i, Small M Ω (f i)) (hx : Tendsto f l (𝓝 X)) : Small M Ω X :=
  (isClosed_small M Ω).mem_of_tendsto hx (Eventually.of_forall hf)

end RieszBases.Cancellation
