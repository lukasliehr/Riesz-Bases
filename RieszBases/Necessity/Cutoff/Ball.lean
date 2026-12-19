module

public import RieszBases.Necessity.Cutoff.Relative

@[expose] public section

/-!
# Uniform gauge balls and integrated actions
-/

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace

noncomputable section

namespace RieszBases.Cutoff

variable {H X K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {p : CircleCut.Pairing X K} {ι : X →ₗ[ℂ] H} {a b : ℝ} {x y : H}

theorem ball_add (hx : x ∈ ball p ι a) (hy : y ∈ ball p ι b) : x + y ∈ ball p ι (a+b) := by
  refine map_mem_closure₂ continuous_add hx hy ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact ⟨u + v, (gauge_add _ _ _).trans (add_le_add hu hv), map_add _ _ _⟩

theorem ball_zero (ha : 0 ≤ a) : (0:H) ∈ ball p ι a :=
  subset_closure ⟨0, (gauge_zero p).le.trans ha, map_zero _⟩

theorem ball_sum {I : Type*} (s : Finset I) (f : I → H)
    (h : ∀ i ∈ s, f i ∈ ball p ι a) : ∑ i ∈ s, f i ∈ ball p ι (s.card * a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, card_empty, Nat.cast_zero, zero_mul]; exact ball_zero le_rfl
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (_ * a)]
    exact ball_add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem ball_convex (p : CircleCut.Pairing X K) (ι : X →ₗ[ℂ] H) (a : ℝ) :
    Convex ℝ (ball p ι a) := by
  refine Convex.closure ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ c d hc hd he
  refine ⟨(c:ℂ) • x + (d:ℂ) • y, ?_, ?_⟩
  · refine (gauge_add _ _ _).trans ?_
    rw [gauge_smul, gauge_smul, Complex.norm_of_nonneg hc, Complex.norm_of_nonneg hd]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)).trans
      (by rw [← add_mul, he, one_mul])
  · rw [map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]

variable [CompleteSpace H] {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
  {r : Relative H X K} {z : ℕ → H}

theorem Relative.null_integral {f : A → ℕ → H} {M : ℝ}
    (hi : ∀ n, Integrable (fun t => f t n) μ)
    (hb : ∀ t n, f t n ∈ ball r.p r.ι M) (hv : ∀ t, r.Null (f t)) :
    r.Null (fun n => ∫ t, f t n ∂μ) := by
  refine ⟨⟨M, fun n => (ball_convex r.p r.ι M).integral_mem isClosed_closure
    (ae_of_all _ fun t => hb t n) (hi n)⟩, ?_⟩
  intro L hL
  simp_rw [← L.integral_comp_comm (hi _)]
  have he : Tendsto (fun n => ∫ t, L (f t n) ∂μ) atTop (𝓝 (∫ _t, (0:H) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖L‖ * M)
      (fun n => (L.integrable_comp (hi n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => ae_of_all _ fun t => (L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ball_norm r.bound (hb t n)) (norm_nonneg _))
    exact ae_of_all _ fun t => (hv t).2 L hL
  simpa only [integral_zero] using he

end RieszBases.Cutoff
