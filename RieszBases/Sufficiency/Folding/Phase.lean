module

public import RieszBases.Sufficiency.Folding.Sheets

@[expose] public section

/-!
# Frequency arithmetic for a fold

The residues are indexed from zero. The first coordinate of the
frequency is recovered by Euclidean division, including for negative
frequencies.
-/
open MeasureTheory Set Filter Complex
open scoped Real

noncomputable section
namespace RieszBases.Folding

def osc (t : ℝ) : ℂ := Complex.exp (t * (2 * π * I))

theorem osc_norm (t : ℝ) : ‖osc t‖ = 1 := by
  simp [osc, Complex.norm_exp]

theorem osc_add (s t : ℝ) : osc (s + t) = osc s * osc t := by
  simp [osc, add_mul, Complex.exp_add]

theorem osc_int (k : ℤ) : osc k = 1 := by
  simp [osc, Complex.exp_int_mul_two_pi_mul_I]

theorem osc_pow (t : ℝ) (n : ℕ) : osc t ^ n = osc (n * t) := by
  simp [osc, ← Complex.exp_nat_mul, mul_assoc]

theorem osc_injOn : Set.InjOn osc (Ico 0 1) := by
  intro t ht u hu h
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hn : (2 * (π : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  rw [← add_mul] at hk
  have he : t = u + k := by exact_mod_cast mul_right_cancel₀ hn hk
  have l : (-1 : ℤ) < k := by
    have : (-1 : ℝ) < k := by linarith [ht.1,hu.2]
    exact_mod_cast this
  have r : k < 1 := by
    have : (k : ℝ) < 1 := by linarith [ht.2,hu.1]
    exact_mod_cast this
  have : k = 0 := by omega
  simpa [this] using he

variable {m : ℕ}

def root (l : Fin m) : ℂ := osc (l.val / (m : ℝ))

theorem root_injective : Function.Injective (root (m := m)) := by
  intro l k h
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt l.isLt
  have hp (i : Fin m) : (i.val / (m : ℝ)) ∈ Ico 0 1 := by
    refine ⟨by positivity, (div_lt_iff₀ hm).mpr ?_⟩
    rw [one_mul]; exact_mod_cast i.isLt
  exact Fin.ext (by exact_mod_cast (div_left_inj' hm.ne').mp (osc_injOn (hp l) (hp k) h))


def tone (n : ℤ) (t : U) := osc (n * t.val)

def modulator (j : Fin m) (t : U) := osc (j.val * t.val / m)

def combineFreq (j : Fin m) (n : ℤ) := (m : ℤ) * n + j.val

theorem tone_sheet (j l : Fin m) (n : ℤ) (t : U) :
    tone (combineFreq j n) (sheet l t) =
      modulator j t * tone n t * root l ^ j.val := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt l.isLt).ne'
  unfold tone combineFreq root modulator
  rw [osc_pow, ← osc_add, ← osc_add, ← one_mul (osc (_ + _ + _)),
    ← osc_int (n * l.val), ← osc_add]
  congr 1
  rw [sheet_val]
  push_cast
  field_simp
  ring

variable {K Y : Type*}

def assemble [NeZero m] : (Fin m × (ℤ × K)) ≃ (ℤ × K) where
  toFun p := (combineFreq p.1 p.2.1, p.2.2)
  invFun q := (⟨(q.1 % m).toNat, by
    have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have h := Int.emod_lt_of_pos q.1 hm
    omega⟩, q.1 / m, q.2)
  left_inv := by
    rintro ⟨j,n,k⟩
    have hlt : (j.val : ℤ) < m := by exact_mod_cast j.isLt
    have hm : (m : ℤ) ≠ 0 := by omega
    have he : combineFreq j n % m = (j.val : ℤ) := by
      rw [combineFreq, add_comm, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) hlt]
    have hd : combineFreq j n / m = n := by
      apply mul_left_cancel₀ hm
      have h := Int.emod_add_mul_ediv (combineFreq j n) (m : ℤ)
      rw [he, combineFreq] at h
      unfold combineFreq
      linarith
    simp [he, hd]
  right_inv := by
    rintro ⟨n,k⟩
    have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp [combineFreq, Int.toNat_of_nonneg (Int.emod_nonneg n hm), add_comm,
      Int.emod_add_mul_ediv]

def axis (f : K → Y → ℂ) (p : ℤ × K) (z : U × Y) := tone p.1 z.1 * f p.2 z.2

def modulated (f : K → Y → ℂ) (j : Fin m) (p : ℤ × K) (z : U × Y) :=
  modulator j z.1 * axis f p z

theorem axis_sheet [NeZero m] (f : K → Y → ℂ) (p : Fin m × (ℤ × K))
    (z : (U × Y) × Fin m) :
    axis f (assemble p) (unfoldSheet z) =
      modulated f p.1 p.2 z.1 * root z.2 ^ p.1.val := by
  simp only [axis, assemble, Equiv.coe_fn_mk, unfoldSheet, tone_sheet, modulated]
  ring

theorem measurable_osc : Measurable osc := by unfold osc; fun_prop
theorem measurable_tone (n : ℤ) : Measurable (tone n) :=
  measurable_osc.comp (measurable_const.mul measurable_subtype_coe)
theorem measurable_modulator (j : Fin m) : Measurable (modulator j) :=
  measurable_osc.comp ((measurable_const.mul measurable_subtype_coe).div_const _)

end RieszBases.Folding
