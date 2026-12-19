module

public import RieszBases.Sufficiency.Enlargement.Piece

@[expose] public section

/-!
# Backward choice of displacement representatives

The desired representative at the last box is specified exactly. We
round the successive differences, then sum them backwards. The final
reset is an independent rounding of the displacement to the origin.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision.Decomposition

open Criterion Relations Cuts

variable {d q N K : ℕ} {P : Set (Space d)} {B : Normal P} {ρ ε : ℝ} {D : Decomposition B ρ}

private theorem round_le (hN : 0 < N) (x : ℝ) :
    ∃ k : ℤ, |(N:ℝ)⁻¹ * k - x| ≤ 1/N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨⌊N*x⌋, ?_⟩
  rw [← div_eq_inv_mul,abs_le]
  have hu : (⌊N*x⌋:ℝ) / N ≤ x :=
    (div_le_iff₀' hn).mpr (Int.floor_le _)
  have hl : x - 1/N ≤ (⌊N*x⌋:ℝ)/N := by
    rw [le_div_iff₀' hn,mul_sub,mul_div_cancel₀ _ hn.ne']
    linarith [Int.lt_floor_add_one (N*x)]
  constructor <;> linarith [one_div_pos.mpr hn]

theorem round_coset (x v : Space d) {p : Space d → Prop} (hp : ∀ᶠ u in 𝓝 v, p u) :
    ∀ᶠ N : ℕ in atTop, ∃ m : Index d, p (x + scaled N m) := by
  have ht : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact show 0 < 1 / (n:ℝ) by positivity
  filter_upwards [ht.eventually (eventually_near hp), eventually_gt_atTop 0] with N h hN
  choose m hm using fun i => round_le hN (v i - x i)
  refine ⟨m, h _ fun i => ?_⟩
  simp only [scaled, intVec, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
  convert hm i using 2
  ring

def backward (t : Space d) (u : Fin q → Space d) (i : Fin q) :=
  t - ∑ k ∈ Finset.Ici i, u k

theorem backward_next (t : Space d) (u : Fin q → Space d) {i j : Fin q}
    (h : i.val + 1 = j.val) : backward t u i + u i = backward t u j := by
  have he : Finset.Ici i = insert i (Finset.Ici j) := by
    ext k
    simp only [Finset.mem_Ici, Finset.mem_insert]
    omega
  have hn : i ∉ Finset.Ici j := by rw [Finset.mem_Ici]; omega
  rw [backward, backward, he, Finset.sum_insert hn]
  abel

theorem backward_last (t : Space d) (u : Fin q → Space d) {i : Fin q}
    (h : i.val + 1 = q) : backward t u i + u i = t := by
  have he : Finset.Ici i = {i} := by
    ext k
    simp only [Finset.mem_Ici, Finset.mem_singleton]
    omega
  rw [backward, he, Finset.sum_singleton, sub_add_cancel]
