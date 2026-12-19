module

public import RieszBases.Toolkit.PaleyWiener

@[expose] public section

/-!
# Hilbert space facts in function form

For functions `φ i ∈ L²(μ)` we prove, with integrals instead of `Lp` inner products:

* `norm_integral_conj_mul_le`: the Cauchy–Schwarz inequality;
* `bessel_fun`: an upper Riesz bound gives the Bessel inequality;
* `exists_interp_fun`: a lower Riesz bound gives finite interpolation with norm control;
* `sum_sq_le_of_interp`: finite interpolation with norm control gives a lower Riesz bound;
* `integral_norm_sum_sq_of_orthonormal`: Parseval for finite sums of an orthonormal family.
-/

open MeasureTheory Finset
open scoped ComplexConjugate

namespace RieszBases

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι κ : Type*}

theorem integrable_conj_mul {F G : X → ℂ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun x => conj (F x) * G x) μ :=
  (hF.star).integrable_mul hG

theorem memLp_sum_mul {φ : ι → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ) (S : Finset ι) (c : ι → ℂ) :
    MemLp (fun x => ∑ i ∈ S, c i * φ i x) 2 μ :=
  memLp_finsetSum S fun i _ => (hφ i).const_mul (c i)

theorem ofReal_integral_norm_sq (F : X → ℂ) :
    ((∫ x, ‖F x‖ ^ 2 ∂μ : ℝ) : ℂ) = ∫ x, conj (F x) * F x ∂μ := by
  rw [← integral_complex_ofReal]
  congr 1
  funext x
  rw [Complex.conj_mul']
  push_cast
  ring

theorem norm_toLp_eq_sqrt {F : X → ℂ} (hF : MemLp F 2 μ) :
    ‖hF.toLp F‖ = Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), L2_norm_sq_eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]

/-- Cauchy–Schwarz for functions in `L²(μ)`. -/
theorem norm_integral_conj_mul_le {F G : X → ℂ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    ‖∫ x, conj (F x) * G x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖G x‖ ^ 2 ∂μ) := by
  have hinner : inner ℂ (hF.toLp F) (hG.toLp G) = ∫ x, conj (F x) * G x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply]
    ring
  rw [← hinner, ← norm_toLp_eq_sqrt hF, ← norm_toLp_eq_sqrt hG]
  exact norm_inner_le_norm _ _

theorem integral_conj_sum_mul {φ : ι → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ) {f : X → ℂ}
    (hf : MemLp f 2 μ) (S : Finset ι) (a : ι → ℂ) :
    ∫ x, conj (∑ i ∈ S, a i * φ i x) * f x ∂μ =
      ∑ i ∈ S, conj (a i) * ∫ x, conj (φ i x) * f x ∂μ := by
  simp_rw [map_sum, map_mul, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  · intro i _
    simp_rw [mul_assoc]
    exact (integrable_conj_mul (hφ i) hf).const_mul _

theorem integral_conj_mul_sum {φ : ι → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ) {g : X → ℂ}
    (hg : MemLp g 2 μ) (S : Finset ι) (b : ι → ℂ) :
    ∫ x, conj (g x) * (∑ j ∈ S, b j * φ j x) ∂μ =
      ∑ j ∈ S, b j * ∫ x, conj (g x) * φ j x ∂μ := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  · intro j _
    refine ((integrable_conj_mul hg (hφ j)).const_mul (b j)).congr ?_
    exact Filter.Eventually.of_forall fun x => by ring

/-- **Bessel inequality** from an upper Riesz bound, in function form. -/
theorem bessel_fun {φ : ι → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ) {β : ℝ} (hβ : 0 ≤ β)
    (hup : ∀ (S : Finset ι) (c : ι → ℂ),
      ∫ x, ‖∑ i ∈ S, c i * φ i x‖ ^ 2 ∂μ ≤ β * ∑ i ∈ S, ‖c i‖ ^ 2)
    {f : X → ℂ} (hf : MemLp f 2 μ) (S : Finset ι) :
    ∑ i ∈ S, ‖∫ x, conj (φ i x) * f x ∂μ‖ ^ 2 ≤ β * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  set w : ι → ℂ := fun i => ∫ x, conj (φ i x) * f x ∂μ with hw
  set W := ∑ i ∈ S, ‖w i‖ ^ 2 with hWdef
  have hW0 : 0 ≤ W := sum_nonneg fun i _ => sq_nonneg _
  set I := ∫ x, ‖f x‖ ^ 2 ∂μ with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have key : ∫ x, conj (∑ i ∈ S, w i * φ i x) * f x ∂μ = (W : ℂ) := by
    rw [integral_conj_sum_mul hφ hf, hWdef]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul']
  have hcs := norm_integral_conj_mul_le (memLp_sum_mul hφ S w) hf
  rw [key, Complex.norm_real, Real.norm_of_nonneg hW0] at hcs
  have h1 : W ≤ Real.sqrt (β * W) * Real.sqrt I :=
    hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hup S w)) (Real.sqrt_nonneg _))
  have h2 : W ^ 2 ≤ β * W * I := by
    have := pow_le_pow_left₀ hW0 h1 2
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg hβ hW0), Real.sq_sqrt hI0] at this
  rcases hW0.lt_or_eq with hpos | hzero
  · have : W * W ≤ W * (β * I) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  · rw [← hzero]; positivity

/-- **Finite interpolation** for a finite family with a lower Riesz bound. -/
theorem exists_interp_fintype [Fintype κ] {φ : κ → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ) {α : ℝ}
    (hα : 0 < α)
    (hlow : ∀ c : κ → ℂ, α * ∑ i, ‖c i‖ ^ 2 ≤ ∫ x, ‖∑ i, c i * φ i x‖ ^ 2 ∂μ) (v : κ → ℂ) :
    ∃ b : κ → ℂ, (∀ i, ∫ x, conj (φ i x) * (∑ j, b j * φ j x) ∂μ = v i) ∧
      ∫ x, ‖∑ j, b j * φ j x‖ ^ 2 ∂μ ≤ α⁻¹ * ∑ i, ‖v i‖ ^ 2 := by
  classical
  set A : Matrix κ κ ℂ := Matrix.of fun i j => ∫ x, conj (φ i x) * φ j x ∂μ with hA
  have hAb : ∀ (b : κ → ℂ) (i : κ),
      A.mulVec b i = ∫ x, conj (φ i x) * (∑ j, b j * φ j x) ∂μ := by
    intro b i
    rw [integral_conj_mul_sum hφ (hφ i)]
    simp only [hA, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hquad : ∀ b : κ → ℂ, ∑ i, conj (b i) * A.mulVec b i =
      ((∫ x, ‖∑ j, b j * φ j x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro b
    simp_rw [hAb]
    rw [ofReal_integral_norm_sq, integral_conj_sum_mul hφ (memLp_sum_mul hφ _ b)]
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    have h0 : A.mulVec b = 0 := hb
    have hq := hquad b
    simp only [h0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hq
    have hI : ∫ x, ‖∑ j, b j * φ j x‖ ^ 2 ∂μ = 0 := by exact_mod_cast hq.symm
    have hl := hlow b
    rw [hI] at hl
    have hs0 : ∑ i, ‖b i‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖b i‖])
        (sum_nonneg fun i _ => sq_nonneg _)
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖b j‖).1 hs0 i
      (Finset.mem_univ i)
    simpa using this
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 hinj) v
  have hbv : A.mulVec b = v := hb
  refine ⟨b, fun i => by rw [← hAb, hbv], ?_⟩
  set I := ∫ x, ‖∑ j, b j * φ j x‖ ^ 2 ∂μ with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  set B := ∑ i, ‖b i‖ ^ 2 with hBdef
  set V := ∑ i, ‖v i‖ ^ 2 with hVdef
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => sq_nonneg _
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => sq_nonneg _
  have hq := hquad b
  rw [hbv] at hq
  have hIle : I ≤ Real.sqrt B * Real.sqrt V := by
    have hI' : I = ‖∑ i, conj (b i) * v i‖ := by
      rw [hq, Complex.norm_real, Real.norm_of_nonneg hI0]
    rw [hI']
    calc ‖∑ i, conj (b i) * v i‖ ≤ ∑ i, ‖b i‖ * ‖v i‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          rw [norm_mul, Complex.norm_conj]
      _ ≤ Real.sqrt B * Real.sqrt V := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hlb : α * B ≤ I := hlow b
  set s := Real.sqrt B with hs
  set t := Real.sqrt V with ht
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hsB : s ^ 2 = B := Real.sq_sqrt hB0
  have htV : t ^ 2 = V := Real.sq_sqrt hV0
  have hst : α * s ≤ t := by
    rcases hs0.lt_or_eq with hpos | hzero
    · have : s * (α * s) ≤ s * t := by nlinarith
      exact le_of_mul_le_mul_left this hpos
    · rw [← hzero]; simpa using ht0
  have hfin : α * I ≤ V := by
    rw [← htV]
    calc α * I ≤ α * (s * t) := mul_le_mul_of_nonneg_left hIle hα.le
      _ = (α * s) * t := by ring
      _ ≤ t * t := mul_le_mul_of_nonneg_right hst ht0
      _ = t ^ 2 := by ring
  rw [inv_mul_eq_div, le_div_iff₀ hα]
  linarith

/-- **Finite interpolation** (Lemma `lem:hilbfun`(c)): a lower Riesz bound `α` gives, for every
finite `S` and prescribed values `v`, a finite combination `h = ∑_{j ∈ S} a_j φ_j` with
`∫ conj(φ_i) h = v_i` for `i ∈ S` and `∫ |h|² ≤ α⁻¹ ∑_{i ∈ S} |v_i|²`. -/
theorem exists_interp_fun {φ : ι → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ) {α : ℝ} (hα : 0 < α)
    (hlow : ∀ (S : Finset ι) (c : ι → ℂ),
      α * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ∫ x, ‖∑ i ∈ S, c i * φ i x‖ ^ 2 ∂μ)
    (S : Finset ι) (v : ι → ℂ) :
    ∃ a : ι → ℂ, (∀ i ∈ S, ∫ x, conj (φ i x) * (∑ j ∈ S, a j * φ j x) ∂μ = v i) ∧
      ∫ x, ‖∑ j ∈ S, a j * φ j x‖ ^ 2 ∂μ ≤ α⁻¹ * ∑ i ∈ S, ‖v i‖ ^ 2 := by
  classical
  set ext : (S → ℂ) → ι → ℂ := fun b i => if h : i ∈ S then b ⟨i, h⟩ else 0 with hext
  have hext_sum : ∀ {M : Type} [AddCommMonoid M] (b : S → ℂ) (F : ι → ℂ → M),
      ∑ j ∈ S, F j (ext b j) = ∑ j : S, F j (b j) := by
    intro M _ b F
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hext, j.2]
  have hlow' : ∀ c : S → ℂ, α * ∑ i, ‖c i‖ ^ 2 ≤
      ∫ x, ‖∑ i, c i * φ i x‖ ^ 2 ∂μ := by
    intro c
    have h := hlow S (ext c)
    have e1 : ∑ i ∈ S, ‖ext c i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := hext_sum c fun _ z => ‖z‖ ^ 2
    have e2 : ∀ x, ∑ i ∈ S, ext c i * φ i x = ∑ i, c i * φ i x := fun x =>
      hext_sum c fun j z => z * φ j x
    simp_rw [e1, e2] at h
    exact h
  obtain ⟨b, hb1, hb2⟩ := exists_interp_fintype (κ := S) (fun i => hφ i) hα hlow'
    (fun i => v i)
  refine ⟨ext b, fun i hi => ?_, ?_⟩
  · have e2 : ∀ x, ∑ j ∈ S, ext b j * φ j x = ∑ j, b j * φ j x := fun x =>
      hext_sum b fun j z => z * φ j x
    simp_rw [e2]
    exact hb1 ⟨i, hi⟩
  · have e2 : ∀ x, ∑ j ∈ S, ext b j * φ j x = ∑ j, b j * φ j x := fun x =>
      hext_sum b fun j z => z * φ j x
    simp_rw [e2]
    refine hb2.trans (le_of_eq ?_)
    congr 1
    exact (Finset.sum_coe_sort S fun i => ‖v i‖ ^ 2)

/-- **Duality** (Lemma `lem:hilbfun`(d)): if `f` has the coefficients `c_i` on the finite set `S`
and `‖f‖ ≤ C ‖c‖`, then `‖c‖² ≤ C² ‖∑ c_i φ_i‖²`. -/
theorem sum_sq_le_of_interp {φ : ι → X → ℂ} (hφ : ∀ i, MemLp (φ i) 2 μ) (S : Finset ι)
    (c : ι → ℂ) {f : X → ℂ} (hf : MemLp f 2 μ)
    (hfc : ∀ i ∈ S, ∫ x, conj (φ i x) * f x ∂μ = c i) {C : ℝ} (hC : 0 ≤ C)
    (hfn : Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ C * Real.sqrt (∑ i ∈ S, ‖c i‖ ^ 2)) :
    ∑ i ∈ S, ‖c i‖ ^ 2 ≤ C ^ 2 * ∫ x, ‖∑ i ∈ S, c i * φ i x‖ ^ 2 ∂μ := by
  set W := ∑ i ∈ S, ‖c i‖ ^ 2 with hWdef
  have hW0 : 0 ≤ W := sum_nonneg fun i _ => sq_nonneg _
  set G := ∫ x, ‖∑ i ∈ S, c i * φ i x‖ ^ 2 ∂μ with hGdef
  have hG0 : 0 ≤ G := integral_nonneg fun x => sq_nonneg _
  have key : ∫ x, conj (∑ i ∈ S, c i * φ i x) * f x ∂μ = (W : ℂ) := by
    rw [integral_conj_sum_mul hφ hf, hWdef]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    rw [hfc i hi, Complex.conj_mul']
  have hcs := norm_integral_conj_mul_le (memLp_sum_mul hφ S c) hf
  rw [key, Complex.norm_real, Real.norm_of_nonneg hW0] at hcs
  have h1 : W ≤ Real.sqrt G * (C * Real.sqrt W) :=
    hcs.trans (mul_le_mul_of_nonneg_left hfn (Real.sqrt_nonneg _))
  set w := Real.sqrt W with hw
  set g := Real.sqrt G with hg
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hwW : w ^ 2 = W := Real.sq_sqrt hW0
  have hgG : g ^ 2 = G := Real.sq_sqrt hG0
  have h2 : w ≤ C * g := by
    rcases hw0.lt_or_eq with hpos | hzero
    · have : w * w ≤ w * (C * g) := by nlinarith
      exact le_of_mul_le_mul_left this hpos
    · rw [← hzero]; positivity
  rw [← hwW, ← hgG]
  calc w ^ 2 ≤ (C * g) ^ 2 := pow_le_pow_left₀ hw0 h2 2
    _ = C ^ 2 * g ^ 2 := by ring

/-- **Parseval for finite sums** (Lemma `lem:hilbfun`(e)). -/
theorem integral_norm_sum_sq_of_orthonormal [DecidableEq ι] {φ : ι → X → ℂ}
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, conj (φ i x) * φ j x ∂μ = if i = j then 1 else 0) (S : Finset ι)
    (c : ι → ℂ) :
    ∫ x, ‖∑ i ∈ S, c i * φ i x‖ ^ 2 ∂μ = ∑ i ∈ S, ‖c i‖ ^ 2 := by
  have h := ofReal_integral_norm_sq (μ := μ) (fun x => ∑ i ∈ S, c i * φ i x)
  rw [integral_conj_sum_mul hφ (memLp_sum_mul hφ S c)] at h
  have hin : ∀ i ∈ S, ∫ x, conj (φ i x) * ∑ j ∈ S, c j * φ j x ∂μ = c i := by
    intro i hi
    rw [integral_conj_mul_sum hφ (hφ i)]
    simp [horth, hi]
  rw [Finset.sum_congr rfl fun i hi => by rw [hin i hi]] at h
  have h2 : ∑ i ∈ S, conj (c i) * c i = ((∑ i ∈ S, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
  exact_mod_cast h.trans h2

end RieszBases
