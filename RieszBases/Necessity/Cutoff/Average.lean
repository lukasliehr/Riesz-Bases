module

public import RieszBases.Necessity.Cutoff.Transfer

@[expose] public section

/-!
# Finite means for stationary tests

The mean ergodic argument only needs finite averages close to the
smallest norm. We use binary averages to avoid measurability assumptions
on the symbol orbit. The parallelogram identity makes near-minimizers
uniformly close to all their translates.
-/

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

inductive Mean
  | point : ℝ → Mean
  | mid : Mean → Mean → Mean

namespace Mean

instance : Nonempty Mean := ⟨.point 0⟩

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def eval (v : ℝ → K) : Mean → K
  | point t => v t
  | mid a b => ((2:ℂ)⁻¹) • (eval v a + eval v b)

def shift (t : ℝ) : Mean → Mean
  | point s => point (s+t)
  | mid a b => mid (shift t a) (shift t b)

theorem shift_eval (t : ℝ) (v : ℝ → K) (a : Mean) :
    (a.shift t).eval v = a.eval (fun s => v (s+t)) := by
  induction a with
  | point => rfl
  | mid _ _ h₁ h₂ => simp only [shift, eval, h₁, h₂]

theorem inner_left (v : ℝ → K) (x : K) (a : Mean) :
    ⟪a.eval v, x⟫_ℂ = a.eval (fun s => ⟪v s, x⟫_ℂ) := by
  induction a with
  | point => rfl
  | mid _ _ h₁ h₂ =>
    simp only [eval, inner_smul_left, inner_add_left, h₁, h₂, map_inv₀, map_ofNat, smul_eq_mul]

theorem inner_right (v : ℝ → K) (x : K) (a : Mean) :
    ⟪x, a.eval v⟫_ℂ = a.eval (fun s => ⟪x, v s⟫_ℂ) := by
  induction a with
  | point => rfl
  | mid _ _ h₁ h₂ =>
    simp only [eval, inner_smul_right, inner_add_right, h₁, h₂, smul_eq_mul]


theorem stationary {v : ℝ → K} (hs : ∀ s t u, ⟪v (s+u), v (t+u)⟫_ℂ = ⟪v s, v t⟫_ℂ)
    (a : Mean) (u : ℝ) : ‖(a.shift u).eval v‖ = ‖a.eval v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [shift_eval, norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp_rw [inner_left, inner_right, hs]

theorem norm_le {v : ℝ → K} {C : ℝ} (h : ∀ t, ‖v t‖ ≤ C) (a : Mean) :
    ‖a.eval v‖ ≤ C := by
  induction a with
  | point s => exact h s
  | mid a b ha hb =>
    rw [eval, norm_smul, norm_inv, Complex.norm_ofNat, inv_mul_le_iff₀ (by norm_num)]
    exact (norm_add_le _ _).trans (by linarith)

theorem sub (a : Mean) (f g : ℝ → K) :
    a.eval (fun s => f s - g s) = a.eval f - a.eval g := by
  induction a with
  | point => rfl
  | mid _ _ h₁ h₂ =>
    simp only [eval, h₁, h₂]
    rw [← smul_sub]
    congr 1
    abel

theorem smul (a : Mean) (c : ℂ) (f : ℝ → K) :
    a.eval (fun s => c • f s) = c • a.eval f := by
  induction a with
  | point => rfl
  | mid _ _ h₁ h₂ =>
    simp only [eval, h₁, h₂]
    rw [← smul_add, smul_comm]

theorem re_le {v : ℝ → ℂ} {C : ℝ} (h : ∀ t, (v t).re ≤ C) (a : Mean) :
    (a.eval v).re ≤ C := by
  induction a with
  | point s => exact h s
  | mid a b ha hb =>
    rw [eval, smul_eq_mul, ← div_eq_inv_mul]
    norm_num
    linarith

theorem nonneg_re {v : ℝ → ℂ} (h : ∀ t, 0 ≤ (v t).re) (a : Mean) :
    0 ≤ (a.eval v).re := by
  induction a with
  | point s => exact h s
  | mid a b ha hb =>
    rw [eval, smul_eq_mul, ← div_eq_inv_mul]
    norm_num
    linarith

theorem tendsto_zero {v : ℕ → ℝ → K} (h : ∀ t, Tendsto (fun n => v n t) atTop (𝓝 0)) (a : Mean) :
    Tendsto (fun n => a.eval (v n)) atTop (𝓝 0) := by
  induction a with
  | point t => exact h t
  | mid a b ha hb => simpa [eval] using (ha.add hb).const_smul ((2:ℂ)⁻¹)

def infSq (v : ℝ → K) := ⨅ a : Mean, ‖a.eval v‖ ^ 2

theorem infSq_le (v : ℝ → K) (a : Mean) : infSq v ≤ ‖a.eval v‖ ^ 2 :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => sq_nonneg _⟩ a

theorem exists_good (v : ℝ → K) (n : ℕ) :
    ∃ a : Mean, ‖a.eval v‖ ^ 2 < infSq v + 1 / (n+1 : ℝ) :=
  exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))

def good (v : ℝ → K) (n : ℕ) : Mean := (exists_good v n).choose

theorem par_bound (v : ℝ → K) (a b : Mean) :
    ‖a.eval v - b.eval v‖ ^ 2 ≤
      2 * (‖a.eval v‖ ^ 2 + ‖b.eval v‖ ^ 2 - 2 * infSq v) := by
  have h := infSq_le v (mid a b)
  rw [eval, norm_smul, norm_inv, Complex.norm_ofNat] at h
  nlinarith only [h, parallelogram_law_with_norm ℂ (a.eval v) (b.eval v)]

theorem norm_sub_good (v : ℝ → K) (n m : ℕ) (h : n ≤ m) :
    ‖(good v n).eval v - (good v m).eval v‖ ≤ Real.sqrt (4 * (1 / (n+1:ℝ))) := by
  apply Real.le_sqrt_of_sq_le
  refine (par_bound v _ _).trans ?_
  have hnm : 1 / (m+1:ℝ) ≤ 1 / (n+1:ℝ) := one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  unfold good
  linarith [(exists_good v n).choose_spec, (exists_good v m).choose_spec]

theorem norm_shift_good {v : ℝ → K}
    (hs : ∀ s t u, ⟪v (s+u), v (t+u)⟫_ℂ = ⟪v s, v t⟫_ℂ) (n : ℕ) (u : ℝ) :
    ‖((good v n).shift u).eval v - (good v n).eval v‖ ≤ Real.sqrt (4 * (1 / (n+1:ℝ))) := by
  apply Real.le_sqrt_of_sq_le
  refine (par_bound v _ _).trans ?_
  rw [stationary hs]
  unfold good
  linarith [(exists_good v n).choose_spec]

theorem rate : Tendsto (fun n : ℕ => Real.sqrt (4 * (1 / (n+1:ℝ)))) atTop (𝓝 0) := by
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4 |>.sqrt

end Mean
