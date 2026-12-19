module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Differentiating a relation on a regular level set

Only a first derivative is needed. An implicit parametrization of the
level set has derivative the inclusion of the kernel. A function vanishing
on the level set must therefore have derivative zero on the kernel.
-/

open Filter Topology
open scoped ComplexConjugate

namespace RieszBases.Relations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem derivative_zero_on_kernel {p f : E → ℂ} {P F : E →L[ℝ] ℂ}
    {x : E} (hp : HasStrictFDerivAt p P x) (hP : Function.Surjective P)
    (hf : HasFDerivAt f F x) (hz : ∀ᶠ y in 𝓝 x, p y = p x → f y = 0)
    (v : E) (hv : P v = 0) : F v = 0 := by
  have hr : P.range = ⊤ := LinearMap.range_eq_top.mpr hP
  let ψ := hp.implicitFunction p P hr (p x)
  have he : ψ 0 = x := hp.implicitFunction_apply_image hr
  have hψ : HasFDerivAt ψ P.ker.subtypeL 0 := (hp.to_implicitFunction hr).hasFDerivAt
  have hc : Tendsto ψ (𝓝 0) (𝓝 x) := he ▸ hψ.continuousAt.tendsto
  have ht : Tendsto (fun u : P.ker => (p x,u)) (𝓝 0) (𝓝 (p x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hzero : (f ∘ ψ) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hc.eventually hz, ht.eventually (hp.map_implicitFunction_eq hr)] with u h1 h2
    exact h1 h2
  have hf' : HasFDerivAt f F (ψ 0) := by rwa [he]
  have h := (hf'.comp 0 hψ).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) (0 : P.ker)).congr_of_eventuallyEq hzero)
  exact congrArg (fun A : P.ker →L[ℝ] ℂ => A ⟨v,hv⟩) h

/-- Two complex values with nonzero real Jacobian span the target over ℝ. -/
theorem real_span_of_minor {a b : ℂ} (h : a * conj b - b * conj a ≠ 0) (z : ℂ) :
    ∃ r s : ℝ, z = (r : ℂ) * a + (s : ℂ) * b := by
  let d := a * conj b - b * conj a
  have hn : d ≠ 0 := h
  have hc : conj d = -d := by simp only [d,map_sub,map_mul,Complex.conj_conj]; ring
  have hr : conj ((z * conj b - b * conj z) / d) = (z * conj b - b * conj z) / d := by
    rw [map_div₀,hc,div_neg,← neg_div]
    congr 1
    simp only [map_sub,map_mul,Complex.conj_conj]
    ring
  have hs : conj ((a * conj z - z * conj a) / d) = (a * conj z - z * conj a) / d := by
    rw [map_div₀,hc,div_neg,← neg_div]
    congr 1
    simp only [map_sub,map_mul,Complex.conj_conj]
    ring
  obtain ⟨r,h1⟩ := Complex.conj_eq_iff_real.mp hr
  obtain ⟨s,h2⟩ := Complex.conj_eq_iff_real.mp hs
  refine ⟨r,s,?_⟩
  rw [← h1,← h2,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hn]
  unfold d
  ring

omit [CompleteSpace E] in
theorem surjectivity_of_minor {P : E →L[ℝ] ℂ} (a b : E)
    (h : P a * conj (P b) - P b * conj (P a) ≠ 0) : Function.Surjective P := by
  intro z
  obtain ⟨r,s,hz⟩ := real_span_of_minor h z
  exact ⟨r • a + s • b,by rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul,
    ← hz]⟩

/-- Jacobian determinant with a third row from a function vanishing
locally on the regular part of p=0. -/
theorem tangent_determinant_zero {p f : E → ℂ} {P F : E →L[ℝ] ℂ} {x : E}
    (hp : HasStrictFDerivAt p P x) (hf : HasFDerivAt f F x)
    (hz : ∀ᶠ y in 𝓝 x, p y = p x → f y = 0) (a b w : E)
    (h : P a * conj (P b) - P b * conj (P a) ≠ 0) :
    (P a * conj (P b) - P b * conj (P a)) * F w +
    (P b * conj (P w) - P w * conj (P b)) * F a +
    (P w * conj (P a) - P a * conj (P w)) * F b = 0 := by
  obtain ⟨r,s,he⟩ := real_span_of_minor h (P w)
  have h0 : P (w - (r • a + s • b)) = 0 := by
    rw [map_sub,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul,he,sub_self]
  have hv := derivative_zero_on_kernel hp (surjectivity_of_minor a b h) hf hz _ h0
  rw [map_sub,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul,sub_eq_zero] at hv
  rw [he,hv]
  simp only [map_add,map_mul,Complex.conj_ofReal]
  ring

end RieszBases.Relations
