module

public import Mathlib

@[expose] public section

/-!
# Reindexed componentwise operators on `ℓ²(ι; E)`

* `lpTwist e T`: the operator `x ↦ (m ↦ T m (x (e m)))` for a bijection `e` of the index set and
  contractions `T m`; it is an isometry if all `T m` are;
* `lpTwist_single`: its action on the elementary vectors;
* `separableSpace_lp`: `ℓ²(ι; E)` is separable for countable `ι` and separable `E`.
-/

open Filter Topology
open scoped InnerProductSpace ENNReal NNReal

namespace RieszBases

section LpTwist

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [InnerProductSpace ℂ E] in
theorem sum_rpow_reindex_le (e : ι ≃ ι) (x : lp (fun _ : ι => E) 2) (s : Finset ι) :
    ∑ m ∈ s, ‖x (e m)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
  classical
  have h : ∑ m ∈ s, ‖x (e m)‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ j ∈ s.map e.toEmbedding, ‖x j‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [Finset.sum_map]; rfl
  rw [h]
  exact lp.sum_rpow_le_norm_rpow (by norm_num) x _

/-- The operator `x ↦ (m ↦ T m (x (e m)))`. -/
noncomputable def lpTwist (e : ι ≃ ι) (T : ι → E →L[ℂ] E) (hT : ∀ m v, ‖T m v‖ ≤ ‖v‖) :
    lp (fun _ : ι => E) 2 →L[ℂ] lp (fun _ : ι => E) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun m => T m (x (e m)),
        memℓp_gen' (C := ‖x‖ ^ (2 : ℝ≥0∞).toReal) fun s =>
          (Finset.sum_le_sum fun m _ => Real.rpow_le_rpow (norm_nonneg _) (hT m _)
            (by norm_num)).trans (sum_rpow_reindex_le e x s)⟩
      map_add' := fun x y => by
        ext m
        show T m ((x + y) (e m)) = T m (x (e m)) + T m (y (e m))
        rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c x => by
        ext m
        show T m ((c • x) (e m)) = c • T m (x (e m))
        rw [lp.coeFn_smul, Pi.smul_apply, map_smul] }
    1 fun x => by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) fun s => ?_
      exact (Finset.sum_le_sum fun m _ => Real.rpow_le_rpow (norm_nonneg _) (hT m _)
        (by norm_num)).trans (sum_rpow_reindex_le e x s)

theorem lpTwist_apply (e : ι ≃ ι) (T : ι → E →L[ℂ] E) (hT : ∀ m v, ‖T m v‖ ≤ ‖v‖)
    (x : lp (fun _ : ι => E) 2) (m : ι) : lpTwist e T hT x m = T m (x (e m)) := rfl

theorem norm_lpTwist (e : ι ≃ ι) (T : ι → E →L[ℂ] E) (hT : ∀ m v, ‖T m v‖ = ‖v‖)
    (x : lp (fun _ : ι => E) 2) : ‖lpTwist e T (fun m v => (hT m v).le) x‖ = ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have e1 := lp.norm_rpow_eq_tsum h2 (lpTwist e T (fun m v => (hT m v).le) x)
  have e2 := lp.norm_rpow_eq_tsum h2 x
  simp only [lpTwist_apply, hT] at e1
  rw [Equiv.tsum_eq e (fun j => ‖x j‖ ^ (2 : ℝ≥0∞).toReal)] at e1
  rw [← e2, show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.rpow_natCast] at e1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e1

theorem lpTwist_single [DecidableEq ι] (e : ι ≃ ι) (T : ι → E →L[ℂ] E)
    (hT : ∀ m v, ‖T m v‖ ≤ ‖v‖) (i : ι) (v : E) :
    lpTwist e T hT (lp.single 2 i v) = lp.single 2 (e.symm i) (T (e.symm i) v) := by
  ext m
  rw [lpTwist_apply, lp.single_apply, lp.single_apply]
  by_cases h : m = e.symm i
  · subst h
    simp
  · have h' : e m ≠ i := fun h'' => h (by rw [← h'', Equiv.symm_apply_apply])
    rw [Pi.single_eq_of_ne h', map_zero, Pi.single_eq_of_ne h]

end LpTwist

/-! ### Separability -/

theorem separableSpace_lp {ι : Type*} [Countable ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (lp (fun _ : ι => E) 2) := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D := hDc.to_subtype
  set S : Set (lp (fun _ : ι => E) 2) :=
    ⋃ s : Finset ι, Set.range fun f : s → D => ∑ i : s, lp.single 2 (i : ι) (f i : E) with hS
  refine ⟨⟨S, Set.countable_iUnion fun s => Set.countable_range _, ?_⟩⟩
  refine Metric.dense_iff.2 fun x ε hε => ?_
  have hsum := lp.hasSum_single (p := 2) (by norm_num) x
  rw [HasSum, Metric.tendsto_nhds] at hsum
  obtain ⟨s, hs⟩ := (hsum (ε / 2) (by positivity)).exists
  set δ := ε / (2 * ((s.card : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hch : ∀ i : s, ∃ d ∈ D, dist (x i) d < δ := fun i => hDd.exists_dist_lt (x i) hδpos
  choose f hfD hf using hch
  refine ⟨∑ i : s, lp.single 2 (i : ι) (f i), ?_, Set.mem_iUnion.2 ⟨s, fun i => ⟨f i, hfD i⟩, rfl⟩⟩
  rw [Metric.mem_ball, dist_comm]
  have h1 : dist x (∑ i ∈ s, lp.single 2 i (x i)) < ε / 2 := by
    rw [dist_comm]; exact hs
  set y : lp (fun _ : ι => E) 2 := ∑ i : s, lp.single 2 (i : ι) (f i) with hy
  set z : lp (fun _ : ι => E) 2 := ∑ i ∈ s, lp.single 2 i (x i) with hz
  have h2 : dist z y ≤ (s.card : ℝ) * δ := by
    have hz' : z = ∑ i : s, lp.single 2 (i : ι) (x i) := by
      rw [hz, ← Finset.sum_coe_sort s]
    rw [hz', hy, dist_eq_norm, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : s, ‖(lp.single 2 (i : ι) (x i) - lp.single 2 (i : ι) (f i) :
          lp (fun _ : ι => E) 2)‖ ≤ ∑ _i : s, δ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← lp.single_sub, lp.norm_single (by norm_num), ← dist_eq_norm]
          exact (hf i).le
      _ = (s.card : ℝ) * δ := by simp
  have h3 : (s.card : ℝ) * δ < ε / 2 := by
    rw [hδ]
    have : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
    _ < ε := by linarith

end RieszBases
