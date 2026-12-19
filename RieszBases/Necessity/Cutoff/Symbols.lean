module

public import RieszBases.Necessity.Cutoff.Cesaro

@[expose] public section

/-!
# A Hilbert space of averaged symbols

Bounded functions on a line are given the pre-inner product obtained by
taking an ultralimit of their finite mean inner products. Passing to the
separation quotient suffices for the circle estimate. The concrete
brackets will be represented by the functions t ↦ x αₜ(y*) Ω.
-/

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def boundedFunctions : Submodule ℂ (ℝ → H) where
  carrier := {f | ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C+D, fun t => (norm_add_le _ _).trans (add_le_add (hC t) (hD t))⟩
  smul_mem' := by
    rintro c f ⟨C,hC⟩
    refine ⟨‖c‖*C, fun t => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

def SamplesSpace := ↥(boundedFunctions H)

namespace SamplesSpace

instance : AddCommGroup (SamplesSpace H) := inferInstanceAs (AddCommGroup (boundedFunctions H))
instance : Module ℂ (SamplesSpace H) := inferInstanceAs (Module ℂ (boundedFunctions H))

variable {H}

def run (x : SamplesSpace H) : ℝ → H := x.val

theorem bounded (x : SamplesSpace H) : ∃ C : ℝ, ∀ t, ‖x.run t‖ ≤ C := x.property

def pairing (x y : SamplesSpace H) :=
  limUnder (hyperfilter ℕ) (fun n => avg n (fun t => ⟪x.run t, y.run t⟫_ℂ))

theorem tendsto_pair (x y : SamplesSpace H) :
    Tendsto (fun n => avg n (fun t => ⟪x.run t, y.run t⟫_ℂ))
      (hyperfilter ℕ) (𝓝 (pairing x y)) := by
  obtain ⟨C, hC⟩ := x.bounded
  obtain ⟨D, hD⟩ := y.bounded
  refine hyperlimit (C := C*D) fun n => avg_norm_le ?_ n
  exact fun t => (norm_inner_le_norm _ _).trans (mul_le_mul (hC t) (hD t)
    (norm_nonneg _) ((norm_nonneg _).trans (hC t)))

theorem run_add (x y : SamplesSpace H) (t : ℝ) :
    (x+y).run t = x.run t + y.run t := rfl

theorem run_smul (c : ℂ) (x : SamplesSpace H) (t : ℝ) :
    (c • x).run t = c • x.run t := rfl

@[ext] theorem ext {x y : SamplesSpace H} (h : ∀ t, x.run t = y.run t) : x = y :=
  Subtype.ext (funext h)

instance : PreInnerProductSpace.Core ℂ (SamplesSpace H) where
  inner := pairing
  conj_inner_symm x y := by
    refine tendsto_nhds_unique
      ((continuous_star.tendsto _).comp (tendsto_pair y x)) ((tendsto_pair x y).congr ?_)
    intro n
    simp only [Function.comp_def, Complex.star_def, ← avg_conj, inner_conj_symm]
  re_inner_nonneg x := by
    refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (tendsto_pair x x))
      (Eventually.of_forall fun n => avg_nonneg ?_ _)
    intro t
    change 0 ≤ RCLike.re (K := ℂ) ⟪x.run t, x.run t⟫_ℂ
    rw [← norm_sq_eq_re_inner]
    positivity
  add_left x y z := by
    refine tendsto_nhds_unique (tendsto_pair _ _)
      (((tendsto_pair x z).add (tendsto_pair y z)).congr ?_)
    intro n
    simp only [run_add, inner_add_left, avg_add]
  smul_left x y r := by
    refine tendsto_nhds_unique (tendsto_pair _ _) (((tendsto_pair x y).const_mul (conj r)).congr ?_)
    intro n
    simp only [run_smul, inner_smul_left, ← smul_eq_mul, avg_smul]

instance : SeminormedAddCommGroup (SamplesSpace H) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (SamplesSpace H) := .ofCore _

end SamplesSpace

abbrev Symbols := SeparationQuotient (SamplesSpace H)

variable {H}

theorem symbol_inner {x y : SamplesSpace H} {c : ℂ}
    (h : Tendsto (fun n => avg n (fun t => ⟪x.run t, y.run t⟫_ℂ)) atTop (𝓝 c)) :
    ⟪SeparationQuotient.mk x, SeparationQuotient.mk y⟫_ℂ = c :=
  tendsto_nhds_unique (x.tendsto_pair y) (h.mono_left Nat.hyperfilter_le_atTop)

end RieszBases.Cutoff
