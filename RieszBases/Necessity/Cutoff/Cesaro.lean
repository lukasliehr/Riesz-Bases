module

public import RieszBases.Necessity.Cutoff.StationaryForm

@[expose] public section

/-!
# Discrete means on a line

The step 1/(n+1) and the length (n+1)² make the scalar means converge
at every real frequency. This supplies a single sequence of positive
averages converging strongly to the fixed projection.
-/

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

def count (n : ℕ) := (n+1)^2

theorem count_pos (n : ℕ) : 0 < count n := by unfold count; positivity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def avg (n : ℕ) (f : ℝ → V) : V :=
  (count n : ℂ)⁻¹ • ∑ j ∈ range (count n), f (j / ↑(n+1:ℕ))

theorem avg_norm_le {C : ℝ} {f : ℝ → V} (h : ∀ t, ‖f t‖ ≤ C) (n : ℕ) : ‖avg n f‖ ≤ C := by
  have hn := count_pos n
  rw [avg, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  exact (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => C) fun _ _ => h _).trans
    (by simp))

theorem avg_add (n : ℕ) (f g : ℝ → V) :
    avg n (fun t => f t + g t) = avg n f + avg n g := by
  simp only [avg, sum_add_distrib, smul_add]

theorem avg_smul (n : ℕ) (c : ℂ) (f : ℝ → V) :
    avg n (fun t => c • f t) = c • avg n f := by
  rw [avg, ← smul_sum, smul_comm, avg]

theorem avg_conj (n : ℕ) (f : ℝ → ℂ) :
    avg n (fun t => conj (f t)) = conj (avg n f) := by
  simp only [avg, smul_eq_mul, map_mul, map_inv₀, map_natCast, map_sum]

theorem avg_nonneg {f : ℝ → ℂ} (h : ∀ t, 0 ≤ (f t).re) (n : ℕ) : 0 ≤ (avg n f).re := by
  simp only [avg, smul_eq_mul, ← div_eq_inv_mul, Complex.div_natCast_re,
    Complex.re_sum]
  exact div_nonneg (sum_nonneg fun _ _ => h _) (by positivity)

theorem avg_phase (n : ℕ) (b : ℝ) :
    avg n (fun t => phase (t*b)) = (count n : ℂ)⁻¹ * dir (count n) (b / ↑(n+1:ℕ)) := by
  rw [avg, smul_eq_mul, dir]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem avg_phase_limit (b : ℝ) : Tendsto (fun n => avg n (fun t => phase (t*b))) atTop
    (𝓝 (({0} : Set ℝ).indicator (1:ℝ → ℂ) b)) := by
  simp_rw [avg_phase]
  by_cases hb : b = 0
  · have hn (n : ℕ) : (count n:ℂ) ≠ 0 := by exact_mod_cast (count_pos n).ne'
    simp [hb, dir, hn]
  rw [Set.indicator_of_notMem (by simpa using hb), tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => (↑(n+1:ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have he := tendsto_const_nhds.div_atTop (a := b) hlim
  have he' := tendsto_const_nhds.div_atTop (a := 2 / |b|) hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he'
  filter_upwards [he.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 3/4))] with n hn
  have hp := count_pos n
  have hd : 0 < (↑(n+1:ℕ):ℝ) := by positivity
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  refine (dir_le hn.le (abs_pos.mpr (div_ne_zero hb hd.ne')) le_rfl _).trans (le_of_eq ?_)
  rw [abs_div, abs_of_pos hd]
  unfold count
  push_cast
  field_simp

variable {H J A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] (d : Model H J A)

theorem Model.avg_flow (x : H) :
    Tendsto (fun n => avg n (fun t => d.flow t x)) atTop
      (𝓝 (d.proj (measurableSet_singleton 0) x)) := by
  refine Model.Acts.tendsto (f := fun n b => avg n (fun t => phase (t*b))) ?_ (d.proj_acts _ _)
    zero_le_one (fun _ _ => avg_norm_le (fun _ => (phase_norm _).le) _)
    (norm_indicator_one_le _) avg_phase_limit
  intro n
  simp only [avg, smul_eq_mul]
  exact Model.Acts.smul _ (Model.Acts.sum _ (fun j _ => d.flow_acts _ _))

end RieszBases.Cutoff
