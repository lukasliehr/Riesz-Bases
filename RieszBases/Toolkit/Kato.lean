module

public import Mathlib

@[expose] public section

/-!
# Orthogonal projections at distance less than one

We prove the two consequences of Kato's projection theorem used in the paper.

* `exists_apply_eq_of_norm_sub_lt_one`: if `‖P - M‖ < 1`, then `M` maps the range of `P` onto the
  range of `M`;
* `eq_of_mul_eq_of_norm_sub_lt_one` (the implication (7.1) of the paper): if `P ≤ Q` and both have
  distance less than one from `M`, then `P = Q`.

Orthogonal projections are elements `P : H →L[ℂ] H` with `IsStarProjection P`.
-/

open Filter Topology
open scoped InnerProductSpace

namespace RieszBases.Kato

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem apply_apply {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) : P (P x) = P x := by
  have := congrArg (fun T : H →L[ℂ] H => T x) hP.isIdempotentElem.eq
  simpa using this

theorem inner_apply_left {P : H →L[ℂ] H} (hP : IsStarProjection P) (x y : H) :
    inner ℂ (P x) y = inner ℂ x (P y) :=
  hP.isSelfAdjoint.isSymmetric x y

omit [CompleteSpace H] in
theorem norm_sub_apply_le {P M : H →L[ℂ] H} {x : H} (hx : P x = x) :
    ‖x - M x‖ ≤ ‖P - M‖ * ‖x‖ := by
  have : x - M x = (P - M) x := by simp [hx]
  rw [this]
  exact (P - M).le_opNorm x

omit [CompleteSpace H] in
/-- If `P x = x`, then `(1 - ‖P - M‖) ‖x‖ ≤ ‖M x‖`. -/
theorem norm_apply_ge {P M : H →L[ℂ] H} {x : H} (hx : P x = x) :
    (1 - ‖P - M‖) * ‖x‖ ≤ ‖M x‖ := by
  have h1 := norm_sub_apply_le (M := M) hx
  have h2 : ‖x‖ ≤ ‖x - M x‖ + ‖M x‖ := by
    calc ‖x‖ = ‖(x - M x) + M x‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - M x‖ + ‖M x‖ := norm_add_le _ _
  nlinarith [norm_nonneg x]


/-- If `‖P - M‖ < 1` for orthogonal projections `P` and `M`, then `M` maps the range of `P` onto
the range of `M`. -/
theorem exists_apply_eq_of_norm_sub_lt_one {P M : H →L[ℂ] H} (hP : IsStarProjection P)
    (hM : IsStarProjection M) (hPM : ‖P - M‖ < 1) {z : H} (hz : M z = z) :
    ∃ x, P x = x ∧ M x = z := by
  set γ := ‖P - M‖ with hγ
  set T : H →L[ℂ] H := M.comp P with hT
  set V : Submodule ℂ H := LinearMap.range (T : H →ₗ[ℂ] H) with hV
  have hγ1 : 0 < 1 - γ := by linarith
  -- the range `V = M (ran P)` is closed, since `M` is bounded below on `ran P`
  have hVcl : IsClosed (V : Set H) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hz
    choose x hx using hu
    set y : ℕ → H := fun n => P (x n) with hy_def
    have hyP : ∀ n, P (y n) = y n := fun n => apply_apply hP (x n)
    have hMy : ∀ n, M (y n) = u n := fun n => hx n
    have hcauchy : CauchySeq y := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq ((1 - γ) * ε) (mul_pos hγ1 hε)
      refine ⟨N, fun n hn => ?_⟩
      have hb := norm_apply_ge (M := M) (show P (y n - y N) = y n - y N by
        rw [map_sub, hyP, hyP])
      rw [map_sub, hMy, hMy] at hb
      have hd := hN n hn
      rw [dist_eq_norm] at hd ⊢
      by_contra hcon
      push Not at hcon
      nlinarith
    obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hMy₀ : M y₀ = z := by
      have h1 : Tendsto (fun n => M (y n)) atTop (𝓝 (M y₀)) :=
        (M.continuous.tendsto y₀).comp hy₀
      simp only [hMy] at h1
      exact tendsto_nhds_unique h1 hlim
    have hPy₀ : P y₀ = y₀ := by
      have h2 : Tendsto (fun n => P (y n)) atTop (𝓝 (P y₀)) :=
        (P.continuous.tendsto y₀).comp hy₀
      simp only [hyP] at h2
      exact tendsto_nhds_unique h2 hy₀
    exact ⟨y₀, by simp [hT, hPy₀, hMy₀]⟩
  -- orthogonal decomposition of `z` with respect to `V`
  have : CompleteSpace V := hVcl.completeSpace_coe
  set v := V.starProjection z with hv_def
  have hvV : v ∈ V := V.starProjection_apply_mem z
  set v' := z - v with hv'_def
  have hv'orth : v' ∈ Vᗮ := V.sub_starProjection_mem_orthogonal z
  obtain ⟨x₀, hx₀⟩ := hvV
  have hx₀' : M (P x₀) = v := hx₀
  have hMv : M v = v := by rw [← hx₀', apply_apply hM]
  have hMv' : M v' = v' := by rw [hv'_def, map_sub, hz, hMv]
  have hPv' : P v' = 0 := by
    have hall : ∀ w, inner ℂ w (P v') = 0 := by
      intro w
      rw [← inner_apply_left hP, ← hMv', ← inner_apply_left hM]
      have hmem : M (P w) ∈ V := ⟨w, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hmem hv'orth
    exact inner_self_eq_zero.1 (hall _)
  have hv'0 : v' = 0 := by
    have h1 : ‖v'‖ ≤ γ * ‖v'‖ := by
      have : (P - M) v' = -v' := by simp [hPv', hMv']
      calc ‖v'‖ = ‖(P - M) v'‖ := by rw [this, norm_neg]
        _ ≤ γ * ‖v'‖ := (P - M).le_opNorm v'
    have : (1 - γ) * ‖v'‖ ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right this hγ1) (norm_nonneg _))
  refine ⟨P x₀, apply_apply hP x₀, ?_⟩
  rw [hx₀', ← sub_eq_zero]
  rw [hv'_def] at hv'0
  rw [← neg_sub, hv'0, neg_zero]

/-- The implication (7.1) of the paper: if `P ≤ Q` (that is, `P * Q = P`) and both `P` and `Q`
have distance less than one from the orthogonal projection `M`, then `P = Q`. -/
theorem eq_of_mul_eq_of_norm_sub_lt_one {P Q M : H →L[ℂ] H} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hM : IsStarProjection M) (hPQ : P * Q = P)
    (hPM : ‖P - M‖ < 1) (hQM : ‖Q - M‖ < 1) : P = Q := by
  -- `Q P = P` by taking adjoints of `P Q = P`
  have hQP : Q * P = P := by
    have h := congrArg star hPQ
    rwa [star_mul, hQ.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq] at h
  have hQx : ∀ x, P x = x → Q x = x := by
    intro x hx
    have := congrArg (fun T : H →L[ℂ] H => T x) hQP
    simp only [show ∀ (A B : H →L[ℂ] H) (y : H), (A * B) y = A (B y) from fun _ _ _ => rfl,
      hx] at this
    exact this
  -- every vector in the range of `Q` lies in the range of `P`
  have key : ∀ y, Q y = y → P y = y := by
    intro y hy
    obtain ⟨x, hPx, hMx⟩ := exists_apply_eq_of_norm_sub_lt_one hP hM hPM (apply_apply hM y)
    have hQyx : Q (y - x) = y - x := by rw [map_sub, hy, hQx x hPx]
    have hb := norm_apply_ge (M := M) hQyx
    rw [map_sub, hMx, sub_self, norm_zero] at hb
    have h1 : 0 < 1 - ‖Q - M‖ := by linarith
    have : ‖y - x‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hb h1) (norm_nonneg _)
    rw [norm_eq_zero, sub_eq_zero] at this
    rw [this, hPx]
  ext v
  have h1 := key (Q v) (apply_apply hQ v)
  have h2 := congrArg (fun T : H →L[ℂ] H => T v) hPQ
  simp only [show ∀ (A B : H →L[ℂ] H) (y : H), (A * B) y = A (B y) from fun _ _ _ => rfl]
    at h2
  rw [← h1, h2]

end RieszBases.Kato
