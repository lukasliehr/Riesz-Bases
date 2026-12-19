module

public import RieszBases.Necessity.Suspension.Stationary

@[expose] public section

/-!
# Choosing the four one-sided phase sequences

First choose a good transverse displacement of size at most 1/(j+1).
Then choose the normal displacement smaller than its square by a second
application of Fubini. For an active inequality the transverse coefficient
therefore decides the limit unless it is zero.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

def sign (σ : Bool) : ℝ := if σ then 1 else -1

@[simp] theorem sign_true : sign true = 1 := rfl
@[simp] theorem sign_false : sign false = -1 := rfl

theorem sign_ne (σ : Bool) : sign σ ≠ 0 := by cases σ <;> norm_num

theorem signed_choice {P : ℝ → Prop} (h : ∀ᵐ r : ℝ, P r) (r : ℝ) (σ : Bool)
    {δ : ℝ} (hd : 0 < δ) : ∃ t, 0 < t ∧ t < δ ∧ P (r + sign σ * t) := by
  cases σ with
  | false =>
    obtain ⟨a,ha,h₁⟩ := exists_mem_Ioo_of_ae h (show r - δ < r by linarith)
    refine ⟨r-a,by linarith [ha.2],by linarith [ha.1],?_⟩
    rwa [sign_false,show r + -1 * (r - a) = a by ring]
  | true =>
    obtain ⟨a,ha,h₁⟩ := exists_mem_Ioo_of_ae h (show r < r + δ by linarith)
    refine ⟨a-r,by linarith [ha.1],by linarith [ha.2],?_⟩
    rwa [sign_true,show r + 1 * (a - r) = a by ring]

/-- Positive displacement sizes in the transverse and normal coordinates. -/
structure Approach where
  t : ℕ → ℝ
  s : ℕ → ℝ
  tpos : ∀ j, 0 < t j
  spos : ∀ j, 0 < s j
  short : ∀ j, s j < t j ^ 2
  lim : Tendsto t atTop (𝓝 0)

theorem exists_approach {P : ℝ → ℝ → Prop} (hp : ∀ᵐ r : ℝ, ∀ᵐ a : ℝ, P a r)
    (a r : ℝ) (σ τ : Bool) :
    ∃ p : Approach, ∀ j, P (a + sign τ * p.s j) (r + sign σ * p.t j) := by
  choose t ht ht' h using fun j : ℕ => signed_choice hp r σ
    (by positivity : 0 < 1 / (j + 1 : ℝ))
  choose s hs hs' hg using fun j => signed_choice (h j) a τ (sq_pos_of_pos (ht j))
  have hl := squeeze_zero (fun j => (ht j).le) (fun j => (ht' j).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨⟨t,s,ht,hs,hs',hl⟩,hg⟩

namespace Approach

variable (p : Approach)

theorem lim_s : Tendsto p.s atTop (𝓝 0) := by
  exact squeeze_zero (fun j => (p.spos j).le) (fun j => (p.short j).le)
    (by simpa using p.lim.pow 2)

theorem lim_ratio : Tendsto (fun j => p.s j / p.t j) atTop (𝓝 0) := by
  refine squeeze_zero (fun j => div_nonneg (p.spos j).le (p.tpos j).le) (fun j => ?_) p.lim
  rw [div_le_iff₀ (p.tpos j), ← sq]
  exact (p.short j).le

theorem eventually_negative (r a : ℝ) : ∀ᶠ j in atTop,
    (r * p.t j + a * p.s j < 0 ↔ r < 0 ∨ r = 0 ∧ a < 0) := by
  have ht : Tendsto (fun j => r + a * (p.s j / p.t j)) atTop (𝓝 r) := by
    simpa using (p.lim_ratio.const_mul a).const_add r
  have he (j : ℕ) : r * p.t j + a * p.s j = (r + a * (p.s j / p.t j)) * p.t j := by
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ (p.tpos j).ne']
  rcases lt_trichotomy r 0 with h | h | h
  · filter_upwards [ht.eventually (gt_mem_nhds h)] with j hj
    exact iff_of_true (by rw [he]; exact mul_neg_of_neg_of_pos hj (p.tpos j)) (Or.inl h)
  · subst r
    filter_upwards with j
    simpa using (mul_lt_mul_iff_left₀ (p.spos j) : a * p.s j < 0 * p.s j ↔ a < 0)
  · filter_upwards [ht.eventually (lt_mem_nhds h)] with j hj
    exact iff_of_false (by rw [he]; exact (mul_pos hj (p.tpos j)).not_gt)
      (by intro hh; rcases hh with h' | h' <;> linarith)

theorem eventually_test (x b r a : ℝ) : ∀ᶠ j in atTop,
    (x + (r * p.t j + a * p.s j) < b ↔ x < b ∨
      x = b ∧ (r < 0 ∨ r = 0 ∧ a < 0)) := by
  have ht : Tendsto (fun j => x + (r * p.t j + a * p.s j)) atTop (𝓝 x) := by
    simpa using ((p.lim.const_mul r).add (p.lim_s.const_mul a)).const_add x
  rcases lt_trichotomy x b with h | h | h
  · filter_upwards [ht.eventually (gt_mem_nhds h)] with j hj
    exact iff_of_true hj (Or.inl h)
  · subst x
    filter_upwards [p.eventually_negative r a] with j hj
    simpa using hj
  · filter_upwards [ht.eventually (lt_mem_nhds h)] with j hj
    exact iff_of_false (not_lt.mpr (le_of_lt hj)) (by intro hh; rcases hh with h' | h' <;> linarith)

end Approach

variable {n : ℕ}

theorem exists_good_approach {K : Set (E^(n+2))} {D : Data n}
    (h : ∀ᵐ r : ℝ, ∀ᵐ a : ℝ, |a| < 1 / 16 → |r| < 1 / 16 → D.Good K a r)
    {a r : ℝ} (ha : |a| < 1 / 32) (hr : |r| < 1 / 32) (σ τ : Bool) :
    ∃ p : Approach, ∀ j, D.Good K (a + sign τ * p.s j) (r + sign σ * p.t j) := by
  obtain ⟨p,hp⟩ := exists_approach h a r σ τ
  have h₁ : Tendsto (fun j => a + sign τ * p.s j) atTop (𝓝 a) := by
    simpa using (p.lim_s.const_mul (sign τ)).const_add a
  have h₂ : Tendsto (fun j => r + sign σ * p.t j) atTop (𝓝 r) := by
    simpa using (p.lim.const_mul (sign σ)).const_add r
  have he : ∀ᶠ j in atTop, D.Good K (a + sign τ * p.s j) (r + sign σ * p.t j) := by
    filter_upwards [h₁.abs.eventually (gt_mem_nhds (ha.trans (by norm_num : (1:ℝ)/32 < 1/16))),
      h₂.abs.eventually (gt_mem_nhds (hr.trans (by norm_num : (1:ℝ)/32 < 1/16)))] with j h₃ h₄
    exact hp j h₃ h₄
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  exact ⟨⟨fun j => p.t (j+N),fun j => p.s (j+N),fun _ => p.tpos _,fun _ => p.spos _,
      fun _ => p.short _,p.lim.comp (tendsto_add_atTop_nat N)⟩,
    fun j => hN (j+N) (Nat.le_add_left _ _)⟩

end RieszBases.Ridge
