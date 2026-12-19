module

public import RieszBases.Planar.LocBessel

@[expose] public section

/-!
# The Debernardi–Lev step: geometry and the pointwise decomposition

We work in `ℝ² = EuclideanSpace ℝ (Fin 2)` with `e₂ = (0, 1)`. For a compact convex `Z'` with
* (N1) `(s, 1/2) ∈ Z'` for `s ∈ [0, 1]`,
* (N2) `0 ≤ z₀ ≤ 1` on `Z'`,

let `thicken Z' = Z' + [-e₂/2, e₂/2]`. For `F` vanishing outside `thicken Z'` we define
`hDec N F` (sums of translates of `F` along `e₂`) and prove that `hDec N F` vanishes outside `Z'`
(`hDec_eq_zero`) and that `F - Dop (hDec N F)` vanishes outside the unit square
(`sub_Dop_hDec_eq_zero`), where `Dop h z = (h (z + e₂/2) - h (z - e₂/2)) / (2i)`.
-/

open MeasureTheory Set Finset Filter Complex
open scoped ComplexConjugate ENNReal Real

namespace RieszBases

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Coordinates in the plane -/

/-- The second unit vector `e₂ = (0, 1)`. -/
noncomputable def e2 : E2 := EuclideanSpace.single 1 1

@[simp] theorem e2_apply_zero : e2 0 = 0 := by simp [e2]

@[simp] theorem e2_apply_one : e2 1 = 1 := by simp [e2]

/-- The point `(s, y)`. -/
noncomputable def pt (s y : ℝ) : E2 := WithLp.toLp 2 ![s, y]

@[simp] theorem pt_apply_zero (s y : ℝ) : pt s y 0 = s := rfl

@[simp] theorem pt_apply_one (s y : ℝ) : pt s y 1 = y := rfl

theorem ext2 {z w : E2} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

@[simp] theorem add_smul_e2_apply_zero (z : E2) (t : ℝ) : (z + t • e2) 0 = z 0 := by simp

@[simp] theorem add_smul_e2_apply_one (z : E2) (t : ℝ) : (z + t • e2) 1 = z 1 + t := by simp

@[simp] theorem sub_smul_e2_apply_zero (z : E2) (t : ℝ) : (z - t • e2) 0 = z 0 := by simp

@[simp] theorem sub_smul_e2_apply_one (z : E2) (t : ℝ) : (z - t • e2) 1 = z 1 - t := by simp

theorem add_smul_e2_add_smul_e2 (z : E2) (s t : ℝ) : z + s • e2 + t • e2 = z + (s + t) • e2 := by
  rw [add_assoc, ← add_smul]

theorem eq_pt_add (z : E2) (c : ℝ) : z = pt (z 0) c + (z 1 - c) • e2 :=
  ext2 (by simp) (by simp)

theorem e_add_smul_e2 (ξ z : E2) (t : ℝ) :
    e ξ (z + t • e2) = e ξ z * Complex.exp (2 * π * I * (t * ξ 1)) := by
  rw [e_add_right]
  congr 1
  simp only [e, e2, inner_smul_right, EuclideanSpace.inner_single_right]
  push_cast
  ring_nf
  simp

/-! ### Moving a real number away from the integers -/

/-- `pushOff η t` moves `t` by at most `η` to a point at distance `≥ η` from `ℤ`. -/
noncomputable def pushOff (η t : ℝ) : ℝ :=
  (round t : ℝ) + if 0 ≤ t - round t then max (t - round t) η else min (t - round t) (-η)

theorem abs_pushOff_sub {η : ℝ} (hη : 0 ≤ η) (t : ℝ) : |pushOff η t - t| ≤ η := by
  unfold pushOff
  split_ifs with h
  · rw [abs_le]
    constructor
    · have := le_max_left (t - round t) η; linarith
    · rcases le_total (t - round t) η with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
  · push Not at h
    rw [abs_le]
    constructor
    · rcases le_total (t - round t) (-η) with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith
    · have := min_le_left (t - round t) (-η); linarith

theorem le_abs_sin_pushOff {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (t : ℝ) :
    Real.sin (π * η) ≤ |Real.sin (π * pushOff η t)| := by
  have hr := abs_sub_round t
  rw [abs_le] at hr
  set n := round t with hn
  set r := t - (n : ℝ) with hr_def
  have hsin : ∀ s : ℝ, |Real.sin (π * ((n : ℝ) + s))| = |Real.sin (π * s)| := by
    intro s
    rw [show π * ((n : ℝ) + s) = π * s + (n : ℝ) * π by ring, Real.sin_add_int_mul_pi, abs_mul]
    simp
  have hmono : ∀ s : ℝ, η ≤ s → s ≤ 1 / 2 → Real.sin (π * η) ≤ Real.sin (π * s) := by
    intro s h1 h2
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  unfold pushOff
  rw [← hn, hsin]
  split_ifs with h
  · have h1 : η ≤ max r η := le_max_right _ _
    have h2 : max r η ≤ 1 / 2 := max_le (by linarith) hη
    have := hmono _ h1 h2
    have hpos : 0 ≤ Real.sin (π * max r η) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [abs_of_nonneg hpos]
    exact this
  · push Not at h
    have h1 : min r (-η) ≤ -η := min_le_right _ _
    have h2 : -(1 / 2) ≤ min r (-η) := le_min (by linarith) (by linarith)
    have := hmono (-min r (-η)) (by linarith) (by linarith)
    rw [show π * -min r (-η) = -(π * min r (-η)) by ring, Real.sin_neg] at this
    have hneg : Real.sin (π * min r (-η)) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(π * min r (-η)))
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      rw [Real.sin_neg] at this
      linarith
    rw [abs_of_nonpos hneg]
    exact this

/-! ### The thickened set -/

/-- `thicken Z' = Z' + [-e₂/2, e₂/2]`. -/
def thicken (Z' : Set E2) : Set E2 := {z | ∃ w ∈ Z', ∃ t : ℝ, |t| ≤ 1 / 2 ∧ z = w + t • e2}

theorem mem_thicken {Z' : Set E2} {w : E2} (hw : w ∈ Z') {t : ℝ} (ht : |t| ≤ 1 / 2) :
    w + t • e2 ∈ thicken Z' :=
  ⟨w, hw, t, ht, rfl⟩

theorem vert_mem {Z' : Set E2} (hcv : Convex ℝ Z') {q : E2} {s r : ℝ} (hq : q ∈ Z')
    (hqs : q + s • e2 ∈ Z') (hr0 : 0 ≤ r) (hrs : r ≤ s) : q + r • e2 ∈ Z' := by
  rcases (hr0.trans hrs).lt_or_eq with hs | hs
  · have := hcv.add_smul_mem hq hqs ⟨div_nonneg hr0 hs.le, (div_le_one hs).2 hrs⟩
    rwa [smul_smul, div_mul_cancel₀ _ hs.ne'] at this
  · have : r = 0 := by linarith
    rw [this, zero_smul, add_zero]
    exact hq

section Normalized

variable {Z' : Set E2} (hcv : Convex ℝ Z')
  (hN1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → pt s (1 / 2) ∈ Z')
  (hN2 : ∀ z ∈ Z', 0 ≤ z 0 ∧ z 0 ≤ 1)

include hN2 in
theorem thicken_coord_zero {z : E2} (hz : z ∈ thicken Z') : 0 ≤ z 0 ∧ z 0 ≤ 1 := by
  obtain ⟨w, hw, t, -, rfl⟩ := hz
  simpa using hN2 w hw

theorem thicken_coord_one {a : ℝ} (ha : ∀ z ∈ Z', |z 1| ≤ a) {z : E2} (hz : z ∈ thicken Z') :
    |z 1| ≤ a + 1 / 2 := by
  obtain ⟨w, hw, t, ht, rfl⟩ := hz
  simp only [add_smul_e2_apply_one]
  exact (abs_add_le _ _).trans (add_le_add (ha w hw) ht)

include hN1 in
theorem unitCube_subset_thicken : unitCube 2 ⊆ thicken Z' := by
  intro z hz
  have h0 := hz 0
  have h1 := hz 1
  refine ⟨pt (z 0) (1 / 2), hN1 _ h0.1 h0.2, z 1 - 1 / 2, ?_, eq_pt_add z (1 / 2)⟩
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

theorem add_half_mem_thicken {w : E2} (hw : w ∈ Z') : w + (1 / 2 : ℝ) • e2 ∈ thicken Z' :=
  mem_thicken hw (by norm_num [abs_of_pos])

theorem sub_half_mem_thicken {w : E2} (hw : w ∈ Z') : w - (1 / 2 : ℝ) • e2 ∈ thicken Z' := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact mem_thicken hw (by norm_num [abs_of_pos])

theorem isCompact_thicken (hc : IsCompact Z') : IsCompact (thicken Z') := by
  have : thicken Z' = (fun p : E2 × ℝ => p.1 + p.2 • e2) '' (Z' ×ˢ Set.Icc (-(1 / 2)) (1 / 2)) := by
    ext z
    simp only [thicken, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc,
      Prod.exists]
    constructor
    · rintro ⟨w, hw, t, ht, rfl⟩
      exact ⟨w, t, ⟨hw, (abs_le.1 ht).1, (abs_le.1 ht).2⟩, rfl⟩
    · rintro ⟨w, t, ⟨hw, h1, h2⟩, rfl⟩
      exact ⟨w, hw, t, abs_le.2 ⟨h1, h2⟩, rfl⟩
  rw [this]
  exact (hc.prod isCompact_Icc).image (by fun_prop)

/-! ### The decomposition -/

/-- The function `h` of Step 3: sums of translates of `F` along `e₂`, upwards from the line
`z₁ = 1/2` and downwards below it. -/
noncomputable def hDec (N : ℕ) (F : E2 → ℂ) (w : E2) : ℂ :=
  if 1 / 2 ≤ w 1 then -2 * I * ∑ k ∈ range N, F (w + ((k : ℝ) + 1 / 2) • e2)
  else 2 * I * ∑ k ∈ range N, F (w - ((k : ℝ) + 1 / 2) • e2)

/-- `Dop h z = (h (z + e₂/2) - h (z - e₂/2)) / (2i)`. -/
noncomputable def Dop (h : E2 → ℂ) (z : E2) : ℂ :=
  (h (z + (1 / 2 : ℝ) • e2) - h (z - (1 / 2 : ℝ) • e2)) / (2 * I)

include hcv hN1 hN2 in
/-- (3a) `hDec N F` vanishes outside `Z'`. -/
theorem hDec_eq_zero {F : E2 → ℂ} (hF : ∀ z ∉ thicken Z', F z = 0) (N : ℕ) {w : E2}
    (hw : w ∉ Z') : hDec N F w = 0 := by
  unfold hDec
  split_ifs with hw1
  · rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun k _ => ?_
    by_contra hne
    have hmem : w + ((k : ℝ) + 1 / 2) • e2 ∈ thicken Z' := by
      by_contra h; exact hne (hF _ h)
    obtain ⟨w', hw', t, ht, heq⟩ := hmem
    have h0 : w' 0 = w 0 := by
      have := congrArg (fun z : E2 => z 0) heq
      simpa using this.symm
    have h1 : w' 1 = w 1 + (k + 1 / 2) - t := by
      have := congrArg (fun z : E2 => z 1) heq
      simp at this
      linarith
    have hq : pt (w 0) (1 / 2) ∈ Z' := by
      have := hN2 w' hw'
      rw [h0] at this
      exact hN1 _ this.1 this.2
    have hw'eq : w' = pt (w 0) (1 / 2) + (w' 1 - 1 / 2) • e2 := by
      rw [← h0]; exact eq_pt_add w' (1 / 2)
    have hweq : w = pt (w 0) (1 / 2) + (w 1 - 1 / 2) • e2 := eq_pt_add w (1 / 2)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ht' := (abs_le.1 ht).2
    refine hw ?_
    rw [hweq]
    exact vert_mem hcv hq (hw'eq ▸ hw') (by linarith) (by linarith)
  · push Not at hw1
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun k _ => ?_
    by_contra hne
    have hmem : w - ((k : ℝ) + 1 / 2) • e2 ∈ thicken Z' := by
      by_contra h; exact hne (hF _ h)
    obtain ⟨w', hw', t, ht, heq⟩ := hmem
    have h0 : w' 0 = w 0 := by
      have := congrArg (fun z : E2 => z 0) heq
      simpa using this.symm
    have h1 : w' 1 = w 1 - (k + 1 / 2) - t := by
      have := congrArg (fun z : E2 => z 1) heq
      simp at this
      linarith
    have hq : w' + (1 / 2 - w' 1) • e2 ∈ Z' := by
      have := hN2 w' hw'
      have hpt' := hN1 _ this.1 this.2
      have : w' + (1 / 2 - w' 1) • e2 = pt (w' 0) (1 / 2) := ext2 (by simp) (by simp)
      rw [this]; exact hpt'
    have hweq : w = w' + (w 1 - w' 1) • e2 := ext2 (by simp [h0]) (by simp)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ht' := (abs_le.1 ht).1
    refine hw ?_
    rw [hweq]
    exact vert_mem hcv hw' hq (by linarith) (by linarith)

/-- Telescoping along the vertical line through `z`. -/
theorem sum_range_shift (φ : ℝ → ℂ) (N : ℕ) :
    ∑ k ∈ range N, φ ((k : ℝ) + 1) - ∑ k ∈ range N, φ (k : ℝ) = φ N - φ 0 := by
  rw [← Finset.sum_sub_distrib]
  have := Finset.sum_range_sub (fun k : ℕ => φ (k : ℝ)) N
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this
  exact this

include hN2 in
/-- (3b) `F - Dop (hDec N F)` vanishes outside the unit square. -/
theorem sub_Dop_hDec_eq_zero {a : ℝ} (ha : ∀ z ∈ Z', |z 1| ≤ a) {F : E2 → ℂ}
    (hF : ∀ z ∉ thicken Z', F z = 0) {N : ℕ} (hN : a + 1 ≤ N) {z : E2}
    (hz : z ∉ unitCube 2) : F z - Dop (hDec N F) z = 0 := by
  have hI : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hcases : z 0 < 0 ∨ 1 < z 0 ∨ z 1 < 0 ∨ 1 < z 1 := by
    by_contra h
    push Not at h
    refine hz fun i => ?_
    fin_cases i
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.2.2.1, h.2.2.2⟩
  set φ : ℝ → ℂ := fun t => F (z + t • e2) with hφ
  have hφ0 : φ 0 = F z := by simp [hφ]
  rcases hcases with h | h | h | h
  rotate_left 2
  · -- below the square
    have hup : hDec N F (z + (1 / 2 : ℝ) • e2) = 2 * I * ∑ k ∈ range N, φ (-(k : ℝ)) := by
      unfold hDec
      rw [ite_eq_right (by simp; linarith)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hφ]
      congr 1
      exact ext2 (by simp) (by simp; ring)
    have hdn : hDec N F (z - (1 / 2 : ℝ) • e2) =
        2 * I * ∑ k ∈ range N, φ (-((k : ℝ) + 1)) := by
      unfold hDec
      rw [ite_eq_right (by simp; linarith)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hφ]
      congr 1
      exact ext2 (by simp) (by simp; ring)
    have hfar : φ (-(N : ℝ)) = 0 := by
      apply hF
      intro hmem
      have := thicken_coord_one ha hmem
      simp only [add_smul_e2_apply_one] at this
      rw [abs_le] at this
      linarith [this.1]
    have htel := sum_range_shift (fun t => φ (-t)) N
    simp only [neg_zero] at htel
    unfold Dop
    rw [hup, hdn, ← hφ0]
    have : (2 * I * ∑ k ∈ range N, φ (-(k : ℝ)) - 2 * I * ∑ k ∈ range N, φ (-((k : ℝ) + 1))) /
        (2 * I) = -(∑ k ∈ range N, φ (-((k : ℝ) + 1)) - ∑ k ∈ range N, φ (-(k : ℝ))) := by
      field_simp
      ring
    rw [this, htel, hfar]
    ring
  · -- above the square
    have hup : hDec N F (z + (1 / 2 : ℝ) • e2) = -2 * I * ∑ k ∈ range N, φ ((k : ℝ) + 1) := by
      unfold hDec
      rw [ite_eq_left (by simp; linarith)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hφ]
      congr 1
      exact ext2 (by simp) (by simp; ring)
    have hdn : hDec N F (z - (1 / 2 : ℝ) • e2) = -2 * I * ∑ k ∈ range N, φ (k : ℝ) := by
      unfold hDec
      rw [ite_eq_left (by simp; linarith)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hφ]
      congr 1
      exact ext2 (by simp) (by simp)
    have hfar : φ N = 0 := by
      apply hF
      intro hmem
      have := thicken_coord_one ha hmem
      simp only [add_smul_e2_apply_one] at this
      rw [abs_le] at this
      linarith [this.2]
    have htel := sum_range_shift φ N
    unfold Dop
    rw [hup, hdn, ← hφ0]
    have : (-2 * I * ∑ k ∈ range N, φ ((k : ℝ) + 1) - -2 * I * ∑ k ∈ range N, φ (k : ℝ)) /
        (2 * I) = -(∑ k ∈ range N, φ ((k : ℝ) + 1) - ∑ k ∈ range N, φ (k : ℝ)) := by
      field_simp
      ring
    rw [this, htel, hfar]
    ring
  all_goals
    -- left or right of the square: everything vanishes on the vertical line
    have hline : ∀ w : E2, w 0 = z 0 → F w = 0 := by
      intro w hw
      apply hF
      intro hmem
      have := thicken_coord_zero hN2 hmem
      rw [hw] at this
      linarith [this.1, this.2]
    have hdec : ∀ w : E2, w 0 = z 0 → hDec N F w = 0 := by
      intro w hw
      unfold hDec
      split_ifs
      · rw [Finset.sum_eq_zero fun k _ => hline _ (by simp [hw]), mul_zero]
      · rw [Finset.sum_eq_zero fun k _ => hline _ (by simp [hw]), mul_zero]
    unfold Dop
    rw [hline z rfl, hdec _ (by simp), hdec _ (by simp)]
    try simp

end Normalized

end RieszBases
