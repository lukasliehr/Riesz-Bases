module

public import RieszBases.Sufficiency.Relations.Core

@[expose] public section

/-!
# Comparing coordinate neighborhoods with norm neighborhoods
-/

open Filter Topology Set Metric

namespace RieszBases.Construction

open Criterion Relations

variable {d : ℕ} {r s : ℝ} {x y z : Space d}

def Near (r : ℝ) (x y : Space d) : Prop := ∀ i, |x i - y i| ≤ r

theorem Near.symm (h : Near r x y) : Near r y x :=
  fun i => by rw [abs_sub_comm]; exact h i

theorem Near.neg (h : Near r x y) : Near r (-x) (-y) := by
  intro i
  rw [PiLp.neg_apply,PiLp.neg_apply,neg_sub_neg,abs_sub_comm]
  exact h _

theorem Near.mono (h : Near r x y) (hrs : r ≤ s) : Near s x y :=
  fun i => le_trans (h i) hrs

theorem Near.trans (h : Near r x y) (g : Near s y z) : Near (r+s) x z := by
  intro i
  exact (abs_sub_le (x i) (y i) (z i)).trans (add_le_add (h i) (g i))

theorem Near.bound (h : Near r x y) (hr : 0 ≤ r) : dist x y ≤ (d+1 : ℝ)*r := by
  rw [dist_eq_norm]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, r^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PiLp.sub_apply,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h _) 2
    _ = (d : ℝ) * r^2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (sq_nonneg _)

theorem near_of_dist_le (h : dist x y ≤ r) : Near r x y := by
  intro i
  simpa only [PiLp.sub_apply,← dist_eq_norm] using (abs_coord_le_norm (x-y) i).trans
    (show ‖x-y‖ ≤ r by rwa [← dist_eq_norm])

theorem eventually_near {p : Space d → Prop} (hp : ∀ᶠ z in 𝓝 x, p z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, Near r z x → p z := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hp
  have ht : Tendsto (fun r : ℝ => (d+1 : ℝ)*r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (d+1 : ℝ))).mul
      (show Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [ht.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with r hr h0
  exact fun z hz => hball (mem_ball.mpr ((hz.bound (le_of_lt (show 0 < r from h0))).trans_lt hr))

theorem eventually_separate (hne : x ≠ y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, Near r z x → Near r z y → False := by
  have hp := dist_pos.mpr hne
  have hx := eventually_near (p := fun z => dist z x < dist x y / 2)
    (Metric.ball_mem_nhds x (half_pos hp))
  have hy := eventually_near (p := fun z => dist z y < dist x y / 2)
    (Metric.ball_mem_nhds y (half_pos hp))
  filter_upwards [hx,hy] with r h1 h2
  intro z hz hz'
  linarith [dist_triangle x z y, dist_comm x z, h1 z hz,h2 z hz']

theorem eventually_scaled_near {p : Space d → Prop} (hp : ∀ᶠ z in 𝓝 x, p z)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, Near (C*r) z x → p z := by
  have ht : Tendsto (fun r : ℝ => C*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := C)).mul
        (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hC hr
  exact ht.eventually (eventually_near hp)

theorem cube0_iff_near : x ∈ cube0 d r ↔ Near r x 0 := by
  simp [cube0, Near]

end RieszBases.Construction
