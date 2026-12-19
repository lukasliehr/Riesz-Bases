module

public import RieszBases.Necessity.Fiber
public import RieszBases.Spectral.Uniqueness
public import RieszBases.Toolkit.LpTwist

@[expose] public section

/-!
# The twisted representation on `ℓ²(ℤ^n; L²(ν))`

For the hull `Y` of a frequency set in `ℤ^{n+1}`, a shift-invariant probability measure `ν` and the
Koopman representation `U`, we define on `𝔥 = ℓ²(ℤ^n; L²(ν))`:

* `twL k`: `(L_k x)_m = U_k x_{m - k''}` (`k'' = Fin.tail k`), a unitary representation `twRep`;
* `twM`, `twMul ψ`: multiplication by `𝟙_{ω(0) = 1}` and by a bounded function in every entry;
* `twR φ k`: `(R x)_m = (φ ∘ (0, m-k)) · x_{m-k}`, the right multiplication by `φ λ_k`;
* `twJ`: `(J x)_m = U_{(0,m)} conj(x_{-m})`, an antiunitary involution;
* `oneH = δ_0 ⊗ 1`.

The right multiplications by invariant `φ` commute with every `L_k`, with `twM` and with every
`twMul ψ`; `R 𝟙 = δ_k ⊗ φ`, `R^* 𝟙 = δ_{-k} ⊗ φ†`, `J (δ_{-k} ⊗ φ†) = δ_k ⊗ φ`, and these vectors
span a dense subspace of the invariant vectors `𝒦 = {x | L_{e₀} x = x}`.
-/

open MeasureTheory Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

namespace RieszBases

/-! ### Conjugation on `L²` -/

section StarLp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem star_zero_Lp : star (0 : Lp ℂ 2 μ) = 0 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (0 : Lp ℂ 2 μ), Lp.coeFn_zero ℂ 2 μ] with a h1 h2
  rw [h1, Pi.star_apply, h2, Pi.zero_apply, star_zero]

theorem norm_star_Lp (f : Lp ℂ 2 μ) : ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star f), eLpNorm_star]

theorem inner_star_star_Lp (f g : Lp ℂ 2 μ) : ⟪star f, star g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star f, Lp.coeFn_star g] with a h1 h2
  rw [h1, h2]
  simp only [Pi.star_apply, RCLike.inner_apply, RCLike.star_def, Complex.conj_conj]
  ring

end StarLp

/-! ### The hull data -/

variable {n : ℕ} {c : (Fin (n + 1) → ℤ) → ℂ} {γ : ℝ} (ν : Measure (Hull c γ))
  [IsProbabilityMeasure ν] (hν : ∀ k, MeasurePreserving (hullAct c γ k) ν ν)

/-- The Hilbert space `ℓ²(ℤ^n; L²(ν))`. -/
noncomputable abbrev TwH := lp (fun _ : Fin n → ℤ => Lp ℂ 2 ν) 2

noncomputable instance : TopologicalSpace.SeparableSpace (TwH ν) := separableSpace_lp

omit [IsProbabilityMeasure ν] in
theorem norm_mulL2_le {ψ : Hull c γ → ℂ} (hψ : Measurable ψ) (hψ1 : ∀ y, ‖ψ y‖ ≤ 1)
    (F : Lp ℂ 2 ν) : ‖mulL2 ν ψ hψ 1 hψ1 F‖ ≤ ‖F‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_mulL2 ν ψ hψ 1 hψ1 F] with a h
  rw [h, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 a)

theorem measurable_hullAct (k : Fin (n + 1) → ℤ) : Measurable (hullAct c γ k) :=
  (continuous_hullAct c γ k).measurable

/-- Koopman operators are multiplicative. -/
theorem koopOp_mulL2 (k : Fin (n + 1) → ℤ) {ψ : Hull c γ → ℂ} (hψ : Measurable ψ)
    (hψ1 : ∀ y, ‖ψ y‖ ≤ 1) (F : Lp ℂ 2 ν) :
    koopOp ν hν k (mulL2 ν ψ hψ 1 hψ1 F) =
      mulL2 ν (ψ ∘ hullAct c γ k) (hψ.comp (measurable_hullAct k)) 1 (fun _ => hψ1 _)
        (koopOp ν hν k F) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_koopOp ν hν k (mulL2 ν ψ hψ 1 hψ1 F),
    (hν k).quasiMeasurePreserving.ae_eq_comp (coeFn_mulL2 ν ψ hψ 1 hψ1 F),
    coeFn_mulL2 ν (ψ ∘ hullAct c γ k) (hψ.comp (measurable_hullAct k)) 1 (fun _ => hψ1 _)
      (koopOp ν hν k F), coeFn_koopOp ν hν k F] with a h1 h2 h3 h4
  simp only [Function.comp_apply] at h1 h2 h3 h4
  rw [h1, h3, h2, h4]

theorem koopOp_star (k : Fin (n + 1) → ℤ) (F : Lp ℂ 2 ν) :
    koopOp ν hν k (star F) = star (koopOp ν hν k F) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_koopOp ν hν k (star F),
    (hν k).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star F),
    Lp.coeFn_star (koopOp ν hν k F), coeFn_koopOp ν hν k F] with a h1 h2 h3 h4
  simp only [Function.comp_apply, Pi.star_apply] at h1 h2 h3 h4
  rw [h1, h3, h2, h4]

omit [IsProbabilityMeasure ν] in
theorem mulL2_congr {ψ ψ' : Hull c γ → ℂ} (hψ : Measurable ψ) (hψ1 : ∀ y, ‖ψ y‖ ≤ 1)
    (hψ' : Measurable ψ') (hψ1' : ∀ y, ‖ψ' y‖ ≤ 1) (h : ψ =ᵐ[ν] ψ') (F : Lp ℂ 2 ν) :
    mulL2 ν ψ hψ 1 hψ1 F = mulL2 ν ψ' hψ' 1 hψ1' F := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2 ν ψ hψ 1 hψ1 F, coeFn_mulL2 ν ψ' hψ' 1 hψ1' F, h] with a h1 h2 h3
  rw [h1, h2, h3]

/-! ### The operators -/

/-- `(L_k x)_m = U_k x_{m - k''}`. -/
noncomputable def twL (k : Fin (n + 1) → ℤ) : TwH ν →L[ℂ] TwH ν :=
  lpTwist (Equiv.subRight (Fin.tail k)) (fun _ => (koopman ν hν).S k)
    (fun _ v => ((koopman ν hν).norm_map k v).le)

theorem twL_apply (k : Fin (n + 1) → ℤ) (x : TwH ν) (m : Fin n → ℤ) :
    twL ν hν k x m = koopOp ν hν k (x (m - Fin.tail k)) := rfl

theorem tail_add (k l : Fin (n + 1) → ℤ) : Fin.tail (k + l) = Fin.tail k + Fin.tail l := rfl

/-- The twisted representation of `ℤ^{n+1}`. -/
noncomputable def twRep : UnitaryRepZd (n + 1) (TwH ν) where
  S := twL ν hν
  map_zero := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun m => ?_)
    show twL ν hν 0 x m = x m
    rw [twL_apply, show Fin.tail (0 : Fin (n + 1) → ℤ) = 0 from rfl, sub_zero,
      ← koopman_S ν hν, (koopman ν hν).map_zero]
    rfl
  map_add k l := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun m => ?_)
    show koopOp ν hν (k + l) (x (m - Fin.tail (k + l))) =
      koopOp ν hν k (koopOp ν hν l (x (m - Fin.tail k - Fin.tail l)))
    rw [tail_add, sub_add_eq_sub_sub, ← koopman_S ν hν, ← koopman_S ν hν, ← koopman_S ν hν,
      (koopman ν hν).map_add]
    rfl
  norm_map k x := norm_lpTwist _ _ (fun _ v => (koopman ν hν).norm_map k v) x

theorem twRep_S (k : Fin (n + 1) → ℤ) : (twRep ν hν).S k = twL ν hν k := rfl

/-- Multiplication by `𝟙_{ω(0) = 1}` in every entry. -/
noncomputable def twM : TwH ν →L[ℂ] TwH ν :=
  lpTwist (Equiv.refl _) (fun _ => hullProj ν) (fun _ v => norm_indL2_le _ v)

omit [IsProbabilityMeasure ν] in
theorem twM_apply (x : TwH ν) (m : Fin n → ℤ) : twM ν x m = hullProj ν (x m) := rfl

/-- Multiplication by a bounded function `ψ` in every entry. -/
noncomputable def twMul (ψ : Hull c γ → ℂ) (hψ : Measurable ψ) (hψ1 : ∀ y, ‖ψ y‖ ≤ 1) :
    TwH ν →L[ℂ] TwH ν :=
  lpTwist (Equiv.refl _) (fun _ => mulL2 ν ψ hψ 1 hψ1) (fun _ v => norm_mulL2_le ν hψ hψ1 v)

omit [IsProbabilityMeasure ν] in
theorem twMul_apply (ψ : Hull c γ → ℂ) (hψ : Measurable ψ) (hψ1 : ∀ y, ‖ψ y‖ ≤ 1)
    (x : TwH ν) (m : Fin n → ℤ) : twMul ν ψ hψ hψ1 x m = mulL2 ν ψ hψ 1 hψ1 (x m) := rfl

/-- The point `(0, m)` of `ℤ^{n+1}`. -/
def cons0 (m : Fin n → ℤ) : Fin (n + 1) → ℤ := Fin.cons 0 m

/-- `(R_{φ,k} x)_m = (φ ∘ (0, m - k)) · x_{m-k}`. -/
noncomputable def twR (φ : Hull c γ → ℂ) (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1)
    (k : Fin n → ℤ) : TwH ν →L[ℂ] TwH ν :=
  lpTwist (Equiv.subRight k)
    (fun m => mulL2 ν (φ ∘ hullAct c γ (cons0 (m - k))) (hφ.comp (measurable_hullAct _)) 1
      (fun _ => hφ1 _))
    (fun _ v => norm_mulL2_le ν _ _ v)

omit [IsProbabilityMeasure ν] in
theorem twR_apply (φ : Hull c γ → ℂ) (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1)
    (k : Fin n → ℤ) (x : TwH ν) (m : Fin n → ℤ) :
    twR ν φ hφ hφ1 k x m =
      mulL2 ν (φ ∘ hullAct c γ (cons0 (m - k))) (hφ.comp (measurable_hullAct _)) 1
        (fun _ => hφ1 _) (x (m - k)) := rfl

/-- The vector `δ_0 ⊗ 1`. -/
noncomputable def oneH : TwH ν := lp.single 2 0 (oneLp ν)

/-! ### Invariant functions and the commutation relations -/

/-- `φ` is invariant under the shifts `(r, 0)`, `r ∈ ℤ`. -/
def IsInvFn (φ : Hull c γ → ℂ) : Prop :=
  ∀ r : ℤ, (φ ∘ hullAct c γ (Fin.cons r 0)) =ᵐ[ν] φ

theorem cons0_sub_add (m k : Fin n → ℤ) (j : Fin (n + 1) → ℤ) :
    cons0 (m - Fin.tail j - k) + j = Fin.cons (j 0) 0 + cons0 (m - k) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [cons0]
  · simp only [cons0, Pi.add_apply, Fin.cons_succ, Pi.sub_apply, Fin.tail, Pi.zero_apply]
    ring

theorem cons0_zero : cons0 (0 : Fin n → ℤ) = 0 := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem cons0_add (a b : Fin n → ℤ) : cons0 (a + b) = cons0 a + cons0 b := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [cons0]

theorem cons0_neg (a : Fin n → ℤ) : cons0 (-a) = -cons0 a := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [cons0]

theorem tail_cons0 (a : Fin n → ℤ) : Fin.tail (cons0 a) = a := rfl

/-- Right multiplications by invariant functions commute with the twisted representation. -/
theorem twR_comm_twL {φ : Hull c γ → ℂ} (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1)
    (hinv : IsInvFn ν φ) (k : Fin n → ℤ) (j : Fin (n + 1) → ℤ) :
    twR ν φ hφ hφ1 k ∘L twL ν hν j = twL ν hν j ∘L twR ν φ hφ hφ1 k := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun m => ?_)
  show twR ν φ hφ hφ1 k (twL ν hν j x) m = twL ν hν j (twR ν φ hφ hφ1 k x) m
  rw [twR_apply, twL_apply, twL_apply, twR_apply, koopOp_mulL2, sub_right_comm]
  refine mulL2_congr ν _ _ _ _ ?_ _
  have h1 := (hν (cons0 (m - k))).quasiMeasurePreserving.ae_eq_comp (hinv (j 0))
  filter_upwards [h1] with y hy
  simp only [Function.comp_apply] at hy ⊢
  rw [← hullAct_add, cons0_sub_add, hullAct_add, hy]

omit [IsProbabilityMeasure ν] in
theorem mulL2_comm {ψ ψ' : Hull c γ → ℂ} (hψ : Measurable ψ) (hψ1 : ∀ y, ‖ψ y‖ ≤ 1)
    (hψ' : Measurable ψ') (hψ1' : ∀ y, ‖ψ' y‖ ≤ 1) (F : Lp ℂ 2 ν) :
    mulL2 ν ψ hψ 1 hψ1 (mulL2 ν ψ' hψ' 1 hψ1' F) = mulL2 ν ψ' hψ' 1 hψ1' (mulL2 ν ψ hψ 1 hψ1 F) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2 ν ψ hψ 1 hψ1 (mulL2 ν ψ' hψ' 1 hψ1' F),
    coeFn_mulL2 ν ψ' hψ' 1 hψ1' F, coeFn_mulL2 ν ψ' hψ' 1 hψ1' (mulL2 ν ψ hψ 1 hψ1 F),
    coeFn_mulL2 ν ψ hψ 1 hψ1 F] with a h1 h2 h3 h4
  rw [h1, h2, h3, h4]; ring

omit [IsProbabilityMeasure ν] in
theorem twR_comm_twMul {φ : Hull c γ → ℂ} (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1)
    (k : Fin n → ℤ) {ψ : Hull c γ → ℂ} (hψ : Measurable ψ) (hψ1 : ∀ y, ‖ψ y‖ ≤ 1) :
    twR ν φ hφ hφ1 k ∘L twMul ν ψ hψ hψ1 = twMul ν ψ hψ hψ1 ∘L twR ν φ hφ hφ1 k := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun m => ?_)
  show twR ν φ hφ hφ1 k (twMul ν ψ hψ hψ1 x) m = twMul ν ψ hψ hψ1 (twR ν φ hφ hφ1 k x) m
  rw [twR_apply, twMul_apply, twMul_apply, twR_apply, mulL2_comm]

omit [IsProbabilityMeasure ν] in
theorem hullProj_eq_mulL2 : hullProj ν = mulL2 ν ((zeroSet c γ).indicator 1)
    (measurable_one.indicator (measurableSet_coord 0)) 1 (norm_indicator_one_le _) :=
  indL2_of_measurableSet (measurableSet_coord 0)

omit [IsProbabilityMeasure ν] in
theorem twR_comm_twM {φ : Hull c γ → ℂ} (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1)
    (k : Fin n → ℤ) : twR ν φ hφ hφ1 k ∘L twM ν = twM ν ∘L twR ν φ hφ hφ1 k := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun m => ?_)
  show twR ν φ hφ hφ1 k (twM ν x) m = twM ν (twR ν φ hφ hφ1 k x) m
  rw [twR_apply, twM_apply, twM_apply, twR_apply, hullProj_eq_mulL2, mulL2_comm]

/-! ### The vector `𝟙` under the right multiplications -/

/-- The class of a bounded function in `L²(ν)`. -/
noncomputable def fnL2 (φ : Hull c γ → ℂ) (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1) :
    Lp ℂ 2 ν := mulL2 ν φ hφ 1 hφ1 (oneLp ν)

theorem coeFn_fnL2 (φ : Hull c γ → ℂ) (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1) :
    fnL2 ν φ hφ hφ1 =ᵐ[ν] φ := by
  have h0 : (oneLp ν : Hull c γ → ℂ) =ᵐ[ν] fun _ => (1 : ℂ) := (memLp_const (1 : ℂ)).coeFn_toLp
  filter_upwards [coeFn_mulL2 ν φ hφ 1 hφ1 (oneLp ν), h0] with a h1 h2
  rw [fnL2, h1, h2, mul_one]

theorem twR_oneH {φ : Hull c γ → ℂ} (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1)
    (k : Fin n → ℤ) : twR ν φ hφ hφ1 k (oneH ν) = lp.single 2 k (fnL2 ν φ hφ hφ1) := by
  rw [oneH, twR, lpTwist_single]
  simp only [Equiv.subRight_symm_apply, zero_add, sub_self, cons0_zero]
  congr 1
  refine mulL2_congr ν _ _ _ _ (ae_of_all _ fun y => ?_) _
  simp [hullAct_zero]

/-- The adjoint function `φ† = conj (φ ∘ (0, -k))`. -/
def daggerFn (φ : Hull c γ → ℂ) (k : Fin n → ℤ) : Hull c γ → ℂ :=
  fun y => star (φ (hullAct c γ (cons0 (-k)) y))

theorem measurable_daggerFn {φ : Hull c γ → ℂ} (hφ : Measurable φ) (k : Fin n → ℤ) :
    Measurable (daggerFn φ k) :=
  continuous_star.measurable.comp (hφ.comp (measurable_hullAct _))

theorem norm_daggerFn_le {φ : Hull c γ → ℂ} (hφ1 : ∀ y, ‖φ y‖ ≤ 1) (k : Fin n → ℤ)
    (y : Hull c γ) : ‖daggerFn φ k y‖ ≤ 1 := by
  rw [daggerFn, norm_star]; exact hφ1 _

theorem inner_oneLp_mulL2 {ψ : Hull c γ → ℂ} (hψ : Measurable ψ) (hψ1 : ∀ y, ‖ψ y‖ ≤ 1)
    (F : Lp ℂ 2 ν) :
    ⟪oneLp ν, mulL2 ν ψ hψ 1 hψ1 F⟫_ℂ =
      ⟪fnL2 ν (star ∘ ψ) (continuous_star.measurable.comp hψ)
        (fun y => by simpa using hψ1 y), F⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  have h0 : (oneLp ν : Hull c γ → ℂ) =ᵐ[ν] fun _ => (1 : ℂ) := (memLp_const (1 : ℂ)).coeFn_toLp
  filter_upwards [h0, coeFn_mulL2 ν ψ hψ 1 hψ1 F, coeFn_fnL2 ν (star ∘ ψ)
    (continuous_star.measurable.comp hψ) (fun y => by simpa using hψ1 y)] with a h1 h2 h3
  rw [h1, h2, h3]
  simp [RCLike.inner_apply]
  ring

theorem twR_adjoint_oneH {φ : Hull c γ → ℂ} (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1)
    (k : Fin n → ℤ) :
    ContinuousLinearMap.adjoint (twR ν φ hφ hφ1 k) (oneH ν) =
      lp.single 2 (-k) (fnL2 ν (daggerFn φ k) (measurable_daggerFn hφ k)
        (norm_daggerFn_le hφ1 k)) := by
  refine ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, oneH, lp.inner_single_left, lp.inner_single_left,
    twR_apply, zero_sub, inner_oneLp_mulL2]
  rfl

/-! ### The antiunitary `J` -/

/-- Conjugation in every entry. -/
noncomputable def lpStar (x : TwH ν) : TwH ν :=
  ⟨fun m => star (x m), by
    refine (memℓp_norm_iff.1 ?_)
    have : (fun m => ‖star (x m)‖) = fun m => ‖x m‖ := funext fun m => norm_star_Lp _
    rw [this]
    exact memℓp_norm_iff.2 (lp.memℓp x)⟩

omit [IsProbabilityMeasure ν] in
theorem lpStar_apply (x : TwH ν) (m : Fin n → ℤ) : lpStar ν x m = star (x m) := rfl

/-- `(J x)_m = U_{(0,m)} conj(x_{-m})`. -/
noncomputable def twJ (x : TwH ν) : TwH ν :=
  lpTwist (Equiv.neg _) (fun m => (koopman ν hν).S (cons0 m))
    (fun _ v => ((koopman ν hν).norm_map _ v).le) (lpStar ν x)

theorem twJ_apply (x : TwH ν) (m : Fin n → ℤ) :
    twJ ν hν x m = koopOp ν hν (cons0 m) (star (x (-m))) := rfl

theorem koopOp_koopOp (a b : Fin (n + 1) → ℤ) (F : Lp ℂ 2 ν) :
    koopOp ν hν a (koopOp ν hν b F) = koopOp ν hν (a + b) F := by
  rw [← koopman_S ν hν, ← koopman_S ν hν, ← koopman_S ν hν, (koopman ν hν).map_add]; rfl

theorem koopOp_zero (F : Lp ℂ 2 ν) : koopOp ν hν 0 F = F := by
  rw [← koopman_S ν hν, (koopman ν hν).map_zero]; rfl

theorem twJ_twJ (x : TwH ν) : twJ ν hν (twJ ν hν x) = x := by
  refine lp.ext (funext fun m => ?_)
  show koopOp ν hν (cons0 m) (star (koopOp ν hν (cons0 (-m)) (star (x (- -m))))) = x m
  rw [← koopOp_star, star_star, neg_neg, koopOp_koopOp, cons0_neg, add_neg_cancel,
    koopOp_zero]

theorem inner_twJ (x y : TwH ν) : ⟪twJ ν hν x, twJ ν hν y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have e : ∀ m, ⟪twJ ν hν x m, twJ ν hν y m⟫_ℂ = ⟪y (-m), x (-m)⟫_ℂ := by
    intro m
    rw [twJ_apply, twJ_apply, ← koopman_S ν hν, (koopman ν hν).inner_map_map, inner_star_star_Lp]
  simp_rw [e]
  exact (Equiv.neg (Fin n → ℤ)).tsum_eq (fun m => ⟪y m, x m⟫_ℂ)

/-- The first unit vector of `ℤ^{n+1}`. -/
def e0Z : Fin (n + 1) → ℤ := Fin.cons 1 0

theorem tail_e0Z : Fin.tail (e0Z : Fin (n + 1) → ℤ) = 0 := rfl

/-- The `L_{e₀}`-invariant vectors. -/
def invSet : Set (TwH ν) := {x | twL ν hν e0Z x = x}

theorem mem_invSet_iff (x : TwH ν) :
    x ∈ invSet ν hν ↔ ∀ m, koopOp ν hν e0Z (x m) = x m := by
  constructor
  · intro h m
    have := congrArg (fun z : TwH ν => z m) h
    simpa [twL_apply, tail_e0Z] using this
  · intro h
    refine lp.ext (funext fun m => ?_)
    show koopOp ν hν e0Z (x (m - Fin.tail e0Z)) = x m
    rw [tail_e0Z, sub_zero, h]

theorem twJ_mem_invSet {x : TwH ν} (hx : x ∈ invSet ν hν) : twJ ν hν x ∈ invSet ν hν := by
  rw [mem_invSet_iff] at hx ⊢
  intro m
  rw [twJ_apply, koopOp_koopOp,
    show (e0Z : Fin (n + 1) → ℤ) + cons0 m = cons0 m + e0Z from add_comm _ _,
    ← koopOp_koopOp, koopOp_star, hx]

theorem twJ_single_dagger {φ : Hull c γ → ℂ} (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1)
    (k : Fin n → ℤ) :
    twJ ν hν (lp.single 2 (-k) (fnL2 ν (daggerFn φ k) (measurable_daggerFn hφ k)
      (norm_daggerFn_le hφ1 k))) = lp.single 2 k (fnL2 ν φ hφ hφ1) := by
  classical
  refine lp.ext (funext fun m => ?_)
  rw [twJ_apply, lp.single_apply, lp.single_apply]
  by_cases hm : m = k
  · subst hm
    rw [Pi.single_eq_same, Pi.single_eq_same]
    refine Lp.ext ?_
    have hstar := Lp.coeFn_star (fnL2 ν (daggerFn φ m) (measurable_daggerFn hφ m)
      (norm_daggerFn_le hφ1 m))
    filter_upwards [coeFn_koopOp ν hν (cons0 m) (star (fnL2 ν (daggerFn φ m)
      (measurable_daggerFn hφ m) (norm_daggerFn_le hφ1 m))),
      (hν (cons0 m)).quasiMeasurePreserving.ae_eq_comp hstar,
      (hν (cons0 m)).quasiMeasurePreserving.ae_eq_comp (coeFn_fnL2 ν (daggerFn φ m)
        (measurable_daggerFn hφ m) (norm_daggerFn_le hφ1 m)),
      coeFn_fnL2 ν φ hφ hφ1] with a h1 h2 h3 h4
    simp only [Function.comp_apply, Pi.star_apply] at h1 h2 h3
    rw [h1, h2, h3, h4, daggerFn, star_star, ← hullAct_add, cons0_neg, neg_add_cancel,
      hullAct_zero]
  · have hm' : -m ≠ -k := fun h => hm (neg_injective h)
    rw [Pi.single_eq_of_ne hm', Pi.single_eq_of_ne hm, star_zero_Lp, map_zero]

end RieszBases
