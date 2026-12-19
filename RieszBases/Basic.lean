module

public import RieszBases.Defs

@[expose] public section

/-!
# Basic facts about exponentials and Riesz bases of exponentials

* `norm_e`: `|e_ξ(x)| = 1`;
* `e_add_left`, `e_add_right`, `e_zero_left`, `e_zero_right`, `conj_e`: multiplicativity of `e`;
* `continuous_e`, `measurable_e`;
* `not_isRieszBasisOfExponentials_empty`: the empty frequency set is never a Riesz basis of
  exponentials when `volume K > 0`;
* `volume_lt_top_of_isRieszBasisOfExponentials`, `volume_lt_top_of_admits`: a nonempty Riesz basis
  of exponentials forces `volume K < ∞`;
* `IsPolytope.isCompact`, `IsPolytope.volume_lt_top`: polytopes are compact, hence of finite
  measure.
-/

open MeasureTheory Set Submodule
open scoped InnerProductSpace ComplexConjugate

namespace RieszBases

variable {d : ℕ}

theorem e_eq_exp_ofReal_mul_I (ξ x : EuclideanSpace ℝ (Fin d)) :
    e ξ x = Complex.exp (((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
  simp only [e]
  congr 1
  push_cast
  ring

/-- `|e_ξ(x)| = 1`. -/
theorem norm_e (ξ x : EuclideanSpace ℝ (Fin d)) : ‖e ξ x‖ = 1 := by
  rw [e_eq_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]

theorem e_add_right (ξ x y : EuclideanSpace ℝ (Fin d)) : e ξ (x + y) = e ξ x * e ξ y := by
  simp only [e, inner_add_right, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_add_left (ξ η x : EuclideanSpace ℝ (Fin d)) : e (ξ + η) x = e ξ x * e η x := by
  simp only [e, inner_add_left, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
theorem e_zero_left (x : EuclideanSpace ℝ (Fin d)) : e 0 x = 1 := by
  simp [e]

@[simp]
theorem e_zero_right (ξ : EuclideanSpace ℝ (Fin d)) : e ξ 0 = 1 := by
  simp [e]

theorem conj_e (ξ x : EuclideanSpace ℝ (Fin d)) : conj (e ξ x) = e (-ξ) x := by
  simp only [e, ← Complex.exp_conj, inner_neg_left, map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  congr 1
  push_cast
  ring

theorem e_mul_conj (ξ x : EuclideanSpace ℝ (Fin d)) : e ξ x * conj (e ξ x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e]
  simp

theorem conj_e_mul (ξ x : EuclideanSpace ℝ (Fin d)) : conj (e ξ x) * e ξ x = 1 := by
  rw [mul_comm, e_mul_conj]

theorem e_ne_zero (ξ x : EuclideanSpace ℝ (Fin d)) : e ξ x ≠ 0 := by
  intro h
  have := norm_e ξ x
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem continuous_e (ξ : EuclideanSpace ℝ (Fin d)) : Continuous (e ξ) := by
  unfold e
  fun_prop

theorem measurable_e (ξ : EuclideanSpace ℝ (Fin d)) : Measurable (e ξ) :=
  (continuous_e ξ).measurable

theorem aestronglyMeasurable_e (ξ : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : AEStronglyMeasurable (e ξ) μ :=
  (continuous_e ξ).aestronglyMeasurable

/-- If `volume K > 0`, then `L²(K)` is nontrivial, so the empty set of frequencies is not a Riesz
basis of exponentials. -/
theorem not_isRieszBasisOfExponentials_empty (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : 0 < volume K) : ¬ IsRieszBasisOfExponentials K ∅ := by
  rintro ⟨-, E, -, hD, -⟩
  have hrange : {x | ∃ ξ, E ξ = x} = (∅ : Set (Lp ℂ 2 (volume.restrict K))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro ⟨ξ, hξ⟩
    exact hξ.elim
  rw [hrange, Submodule.span_empty, Submodule.bot_coe] at hD
  have hall : ∀ f : Lp ℂ 2 (volume.restrict K), f = 0 := by
    intro f
    have h1 := hD.closure_eq
    rw [closure_singleton] at h1
    have : f ∈ ({0} : Set (Lp ℂ 2 (volume.restrict K))) := h1 ▸ Set.mem_univ f
    exact this
  have hex : ∃ n : ℕ,
      volume.restrict K (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : volume.restrict K (⋃ n : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n) = 0 :=
      measure_iUnion_null hcon
    rw [Metric.iUnion_closedBall_nat, Measure.restrict_apply_univ] at this
    exact hK.ne' this
  obtain ⟨n, hn⟩ := hex
  have hfin : volume.restrict K (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n) ≠ ⊤ :=
    (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_closedBall_lt_top).ne
  have hnorm := norm_indicatorConstLp (μ := volume.restrict K) (c := (1 : ℂ))
    (hs := Metric.isClosed_closedBall.measurableSet) (hμs := hfin) (p := 2) two_ne_zero
    ENNReal.ofNat_ne_top
  have hpos : 0 < (volume.restrict K).real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n) := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hn hfin
  have : (0 : ℝ) < ‖(1 : ℂ)‖ *
      (volume.restrict K).real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n) ^
        (1 / (2 : ENNReal).toReal) := by
    rw [norm_one, one_mul]; exact Real.rpow_pos_of_pos hpos _
  rw [← hnorm, hall (indicatorConstLp _ _ _ _), norm_zero] at this
  exact lt_irrefl _ this

/-- A nonempty Riesz basis of exponentials (indeed, a single exponential in `L²(K)`) forces
`volume K < ∞`. -/
theorem volume_lt_top_of_isRieszBasisOfExponentials (K Λ : Set (EuclideanSpace ℝ (Fin d)))
    (hΛ : Λ.Nonempty) (h : IsRieszBasisOfExponentials K Λ) : volume K < ⊤ := by
  obtain ⟨-, E, hE, -⟩ := h
  obtain ⟨ξ, hξ⟩ := hΛ
  have h1 : MemLp (e ξ) 2 (volume.restrict K) := (Lp.memLp (E ⟨ξ, hξ⟩)).ae_eq (hE ⟨ξ, hξ⟩)
  have h2 : MemLp (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) 2 (volume.restrict K) := by
    convert h1.norm using 1
    funext x
    exact (norm_e ξ x).symm
  rw [memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top] at h2
  rcases h2 with h2 | h2
  · exact absurd h2 one_ne_zero
  · simpa using h2

/-- If `volume K > 0` and `K` admits a Riesz basis of exponentials, then `volume K < ∞`. -/
theorem volume_lt_top_of_admits (K : Set (EuclideanSpace ℝ (Fin d))) (hK : 0 < volume K)
    (h : AdmitsRieszBasisOfExponentials K) : volume K < ⊤ := by
  obtain ⟨Λ, hΛ⟩ := h
  rcases Λ.eq_empty_or_nonempty with h | h
  · subst h
    exact absurd hΛ (not_isRieszBasisOfExponentials_empty K hK)
  · exact volume_lt_top_of_isRieszBasisOfExponentials K Λ h hΛ

/-- A set of infinite measure does not admit a Riesz basis of exponentials. -/
theorem not_admits_of_volume_eq_top (K : Set (EuclideanSpace ℝ (Fin d))) (hK : volume K = ⊤) :
    ¬ AdmitsRieszBasisOfExponentials K := fun h =>
  (volume_lt_top_of_admits K (by rw [hK]; exact ENNReal.zero_lt_top) h).ne hK

theorem IsPolytope.isCompact {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) :
    IsCompact P := by
  obtain ⟨V, rfl⟩ := hP
  exact V.finite_toSet.isCompact_convexHull ℝ

theorem IsPolytope.isClosed {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) :
    IsClosed P :=
  hP.isCompact.isClosed

theorem IsPolytope.convex {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) :
    Convex ℝ P := by
  obtain ⟨V, rfl⟩ := hP
  exact convex_convexHull ℝ _

theorem IsPolytope.volume_lt_top {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) :
    volume P < ⊤ :=
  hP.isCompact.measure_lt_top

end RieszBases
