module

public import RieszBases.Basic

@[expose] public section

/-!
# Measure-theoretic facts about convex sets in `ℝ^d`

For a convex set `K ⊆ ℝ^d`:
* `interior_nonempty_of_volume_pos`: if `0 < volume K`, then `K` has nonempty interior;
* `isBounded_of_volume_lt_top`: if `0 < volume K < ∞`, then `K` is bounded. If `K` contains a ball
  `B(x₀, r)` and a point `y` with `|y - x₀| ≥ 2nr`, then by convexity it contains the `n` pairwise
  disjoint balls `B(x₀ + (kr/|y - x₀|)(y - x₀), r/2)`, `0 ≤ k < n`;
* `ae_eq_closure`: `K =ᵐ closure K` (the frontier of a convex set is a null set).
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace RieszBases

variable {d : ℕ}

local notation "E^" d => EuclideanSpace ℝ (Fin d)

/-- A convex set of positive measure has nonempty interior. -/
theorem interior_nonempty_of_volume_pos {K : Set (E^d)} (hK : Convex ℝ K)
    (hK₀ : 0 < volume K) : (interior K).Nonempty := by
  by_contra h
  rw [hK.interior_nonempty_iff_affineSpan_eq_top] at h
  have := Measure.addHaar_affineSubspace (volume : Measure (E^d)) _ h
  exact (measure_mono_null (subset_affineSpan ℝ K) this ▸ hK₀).false

/-- A convex set containing the ball `B(x₀, r)` and the point `y` contains the ball
`B(x₀ + t(y - x₀), (1 - t) r)` for `0 ≤ t < 1`. -/
theorem ball_homothety_subset {K : Set (E^d)} (hK : Convex ℝ K) {x₀ y : E^d} {r : ℝ}
    (hball : ball x₀ r ⊆ K) (hy : y ∈ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ball (x₀ + t • (y - x₀)) ((1 - t) * r) ⊆ K := by
  intro w hw
  have h1t : 0 < 1 - t := by linarith
  set z := x₀ + t • (y - x₀) with hz
  set v := x₀ + (1 - t)⁻¹ • (w - z) with hv_def
  have hv : v ∈ K := by
    apply hball
    rw [mem_ball, dist_eq_norm]
    have : v - x₀ = (1 - t)⁻¹ • (w - z) := by rw [hv_def, add_sub_cancel_left]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1t), inv_mul_lt_iff₀ h1t]
    rw [mem_ball, dist_eq_norm] at hw
    exact hw
  have hw' : w = (1 - t) • v + t • y := by
    rw [hv_def, smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul, hz]
    module
  rw [hw']
  exact hK hv hy h1t.le ht0 (by ring)

/-- A convex set of positive and finite measure is bounded. -/
theorem isBounded_of_volume_lt_top {K : Set (E^d)} (hK : Convex ℝ K) (hK₀ : 0 < volume K)
    (hfin : volume K < ⊤) : Bornology.IsBounded K := by
  by_contra hunb
  obtain ⟨x₀, hx₀⟩ := interior_nonempty_of_volume_pos hK hK₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  have hball' : ball x₀ r ⊆ K := hball.trans interior_subset
  have key : ∀ n : ℕ, (n : ℝ≥0∞) * volume (ball (0 : E^d) (r / 2)) ≤ volume K := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨y, hyK, hy⟩ : ∃ y ∈ K, 2 * n * r ≤ dist y x₀ := by
      by_contra hcon
      push Not at hcon
      exact hunb ((Metric.isBounded_iff_subset_closedBall x₀).2
        ⟨2 * n * r, fun y hy => mem_closedBall.2 (hcon y hy).le⟩)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hR : 0 < dist y x₀ := lt_of_lt_of_le (by positivity) hy
    set R := dist y x₀ with hR_def
    set z : ℕ → E^d := fun k => x₀ + ((k : ℝ) * r / R) • (y - x₀) with hz
    have hsub : ∀ k ∈ Finset.range n, ball (z k) (r / 2) ⊆ K := by
      intro k hk
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
      have ht0 : 0 ≤ (k : ℝ) * r / R := by positivity
      have ht : (k : ℝ) * r / R ≤ 1 / 2 := by
        rw [div_le_iff₀ hR]
        nlinarith
      refine (ball_subset_ball ?_).trans (ball_homothety_subset hK hball' hyK ht0 (by linarith))
      nlinarith
    have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint (fun k => ball (z k) (r / 2)) := by
      intro k _ j _ hkj
      apply ball_disjoint_ball
      rw [dist_eq_norm]
      have hzz : z k - z j = (((k : ℝ) - j) * r / R) • (y - x₀) := by
        simp only [hz]
        module
      rw [hzz, norm_smul, ← dist_eq_norm y x₀, ← hR_def, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos hr, abs_of_pos hR, div_mul_cancel₀ _ hR.ne']
      have h1 : (1 : ℝ) ≤ |(k : ℝ) - j| := by
        rcases lt_or_gt_of_ne hkj with h | h
        · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_pos (by linarith)]
          linarith
        · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]
          linarith
      nlinarith
    calc (n : ℝ≥0∞) * volume (ball (0 : E^d) (r / 2))
        = ∑ k ∈ Finset.range n, volume (ball (z k) (r / 2)) := by
          simp [Measure.addHaar_ball_center volume]
      _ = volume (⋃ k ∈ Finset.range n, ball (z k) (r / 2)) :=
          (measure_biUnion_finset hdisj (fun k _ => measurableSet_ball)).symm
      _ ≤ volume K := measure_mono (iUnion₂_subset hsub)
  have hb : 0 < volume (ball (0 : E^d) (r / 2)) := measure_ball_pos _ _ (by linarith)
  have hbfin : volume (ball (0 : E^d) (r / 2)) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hfin.ne hb.ne').ne
  have := key n
  rw [ENNReal.div_lt_iff (Or.inl hb.ne') (Or.inl hbfin)] at hn
  exact absurd (lt_of_lt_of_le hn this) (lt_irrefl _)

/-- A convex set agrees with its closure up to a null set. -/
theorem ae_eq_closure {K : Set (E^d)} (hK : Convex ℝ K) : K =ᵐ[volume] closure K :=
  (closure_ae_eq_of_null_frontier (hK.addHaar_frontier volume)).symm

/-- A convex set of positive and finite measure has compact closure. -/
theorem isCompact_closure_of_volume_lt_top {K : Set (E^d)} (hK : Convex ℝ K)
    (hK₀ : 0 < volume K) (hfin : volume K < ⊤) : IsCompact (closure K) :=
  (isBounded_of_volume_lt_top hK hK₀ hfin).isCompact_closure

/-- The closure of a convex set of positive measure has nonempty interior. -/
theorem interior_closure_nonempty_of_volume_pos {K : Set (E^d)} (hK : Convex ℝ K)
    (hK₀ : 0 < volume K) : (interior (closure K)).Nonempty :=
  (interior_nonempty_of_volume_pos hK hK₀).mono (interior_mono subset_closure)

end RieszBases
