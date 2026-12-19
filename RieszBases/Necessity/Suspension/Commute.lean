module

public import RieszBases.Necessity.Cutoff.Reflection
public import RieszBases.Necessity.Suspension.Measure
public import RieszBases.Necessity.Suspension.Uniqueness

@[expose] public section

/-!
# Commutation with the joint calculus

Polarization expresses one linear relation between matrix coefficients
as equality of two finite positive measures. The mixed characters test
that equality. Integrating a bounded multiplier gives the same relation,
and a second polarization yields commutation.
-/

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

section Polarization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (A T : H →L[ℂ] H)

def diagEntry (x : H) := ⟪x,T x⟫_ℂ

def polarized (x y : H) : Prop :=
  diagEntry T (adjoint A x + y) + diagEntry T (x - A y) = diagEntry T (adjoint A x - y) + diagEntry T (x + A y)

theorem polarized_iff (x y : H) :
    polarized A T x y ↔
      ⟪adjoint A x, T y⟫_ℂ + ⟪y,T (adjoint A x)⟫_ℂ = ⟪x,T (A y)⟫_ℂ + ⟪A y,T x⟫_ℂ := by
  simp only [polarized,diagEntry,map_add,map_sub,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right]
  constructor <;> intro h
  · linear_combination h / 2
  · linear_combination 2 * h

theorem polarized_of_commutes (h : Commute A T) (h' : Commute (adjoint A) T)
    (x y : H) : polarized A T x y := by
  have he : A (T y) = T (A y) := congrArg (fun F : H →L[ℂ] H => F y) h.eq
  have he' : adjoint A (T x) = T (adjoint A x) :=
    congrArg (fun F : H →L[ℂ] H => F x) h'.eq
  rw [polarized_iff, adjoint_inner_left, he, ← he', adjoint_inner_right]

theorem commutes_of_polarized (h : ∀ x y, polarized A T x y) : Commute A T := by
    refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
    have h₁ := (polarized_iff A T x y).mp (h x y)
    have h₂ := (polarized_iff A T x (Complex.I • y)).mp (h x _)
    rw [map_smul,map_smul,map_smul,inner_smul_right,inner_smul_left,inner_smul_right,
      inner_smul_left,Complex.conj_I] at h₂
    change ⟪x,A (T y)⟫_ℂ = ⟪x,T (A y)⟫_ℂ
    rw [← adjoint_inner_left]
    have h₃ : Complex.I * (⟪adjoint A x, T y⟫_ℂ - ⟪x,T (A y)⟫_ℂ) = 0 := by
      linear_combination (Complex.I * h₁ + h₂) / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left Complex.I_ne_zero)

end Polarization


namespace Data

variable {n : ℕ} (D : Data n)

theorem adjoint_twist (v : E^2) (m : Tail n) :
    adjoint (D.twist v m) = D.twist (-v) (-m) := D.star_twist v m

variable {A : D.W →L[ℂ] D.W}

theorem adjoint_commute_twist (h : ∀ v m, Commute A (D.twist v m)) (v : E^2) (m : Tail n) :
    Commute (adjoint A) (D.twist v m) := by
  have he := congrArg star (h (-v) (-m)).eq
  simp only [star_mul,ContinuousLinearMap.star_eq_adjoint,D.adjoint_twist,neg_neg] at he
  exact he.symm

theorem density_add (x y : D.W) (T : D.W →L[ℂ] D.W) {f : (E^(n+2)) → ℂ}
    (hm : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) (he : ∀ z, ⟪z,T z⟫_ℂ = ∫ t, f t ∂D.density z) :
    diagEntry T x + diagEntry T y = ∫ t, f t ∂(D.density x + D.density y) := by
  have hi (z : D.W) : Integrable f (D.density z) :=
    (integrable_const 1).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  rw [diagEntry,diagEntry,he,he,integral_add_measure (hi x) (hi y)]

theorem density_polarization (h : ∀ v m, Commute A (D.twist v m)) (x y : D.W) :
    D.density (adjoint A x + y) + D.density (x - A y) =
      D.density (adjoint A x - y) + D.density (x + A y) := by
  have hs (z w : D.W) : ∀ᵐ t ∂(D.density z + D.density w), tails t ∈ cCube n :=
    ae_add_measure_iff.mpr ⟨D.density_tail z,D.density_tail w⟩
  refine mixed_unique (hs _ _) (hs _ _) fun v m => ?_
  have hi (z w : D.W) := D.density_add z w (D.twist v m) (measurable_e (pack v m))
    (fun _ => (norm_e _ _).le) (fun u => D.inner_twist_eq u v m)
  exact (hi _ _).symm.trans ((polarized_of_commutes A _ (h v m)
    (D.adjoint_commute_twist h v m) x y).trans (hi _ _))

theorem commute_multiplier (h : ∀ v m, Commute A (D.twist v m)) {T : D.W →L[ℂ] D.W}
    {f : (E^(n+2)) → ℂ} (hm : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1)
    (he : ∀ x, ⟪x,T x⟫_ℂ = ∫ t, f t ∂D.density x) : Commute A T := by
  refine commutes_of_polarized A T fun x y => ?_
  have hi (z w : D.W) := D.density_add z w T hm hb he
  exact (hi _ _).trans ((congrArg (fun μ => ∫ t, f t ∂μ) (D.density_polarization h x y)).trans
    (hi _ _).symm)

/-- Operators commuting with every physical shift commute with joint spectral cuts. -/
theorem commute_cut (h : ∀ v m, Commute A (D.twist v m))
    {B : Set (E^(n+2))} (hB : MeasurableSet B) : Commute A (D.cut B) :=
  D.commute_multiplier h (measurable_one.indicator hB) (norm_indicator_one_le B)
    (fun x => D.inner_cut_eq x hB)

/-- This includes arbitrary real tail translations in the spectral variables. -/
theorem commute_scalar_flow (h : ∀ v m, Commute A (D.twist v m)) (w : E^(n+2)) (s : ℝ) :
    Commute A ((D.scalar w).flow s) :=
  D.commute_multiplier h (measurable_e (s • w)) (fun _ => (norm_e _ _).le)
    (fun x => D.inner_scalar_flow_eq x w s)

end Data

end RieszBases.Suspension
