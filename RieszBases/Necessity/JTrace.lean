module

public import RieszBases.Necessity.Twisted

@[expose] public section

/-!
# The `J`-trace and eigenfunctions on the hull

* `eq_zero_of_inner_single_eq_zero`: an `L_{e₀}`-invariant vector orthogonal to all `δ_k ⊗ φ` with
  bounded invariant `φ` vanishes (test against truncations of its own entries);
* `jtrace`: `⟪𝟙, P Q 𝟙⟫ = ⟪𝟙, Q P 𝟙⟫` for operators commuting with the right multiplications
  `R_{φ,k}` such that `P 𝟙, P^* 𝟙, Q 𝟙, Q^* 𝟙` are invariant (`T^* 𝟙 = J T 𝟙`);
* `exists_eigenpatch`: for `|λ| = 1` there is a measurable `g` with `|g| ∈ {0, 1}`,
  `g ∘ (e₀ ·) = λ g` a.e., such that every `λ`-eigenfunction of `U_{e₀}` vanishes where `g` does
  (no ergodicity needed).
-/

open MeasureTheory Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

namespace RieszBases

variable {n : ℕ} {c : (Fin (n + 1) → ℤ) → ℂ} {γ : ℝ} (ν : Measure (Hull c γ))
  [IsProbabilityMeasure ν] (hν : ∀ k, MeasurePreserving (hullAct c γ k) ν ν)

theorem cons_succ_eq (r : ℤ) :
    (Fin.cons (r + 1) 0 : Fin (n + 1) → ℤ) = e0Z + Fin.cons r 0 := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i
  · simp [e0Z, add_comm]
  · simp [e0Z]

theorem cons_pred_eq (r : ℤ) :
    (Fin.cons (r - 1) 0 : Fin (n + 1) → ℤ) = Fin.cons r 0 + -e0Z := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i
  · simp [e0Z, sub_eq_add_neg]
  · simp [e0Z]

theorem koopOp_cons_of_e0 {f : Lp ℂ 2 ν} (hf : koopOp ν hν e0Z f = f) (r : ℤ) :
    koopOp ν hν (Fin.cons r 0) f = f := by
  have hneg : koopOp ν hν (-e0Z) f = f := by
    conv_lhs => rw [← hf]
    rw [koopOp_koopOp, neg_add_cancel, koopOp_zero]
  induction r using Int.induction_on with
  | zero =>
    rw [show (Fin.cons (0 : ℤ) 0 : Fin (n + 1) → ℤ) = 0 by
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> rfl, koopOp_zero]
  | succ r ih => rw [cons_succ_eq, ← koopOp_koopOp, ih, hf]
  | pred r ih => rw [cons_pred_eq, ← koopOp_koopOp, hneg, ih]

theorem comp_ae_eq_of_koopOp {f : Lp ℂ 2 ν} {k : Fin (n + 1) → ℤ} (hf : koopOp ν hν k f = f) :
    (⇑f ∘ hullAct c γ k) =ᵐ[ν] ⇑f := by
  have h := coeFn_koopOp ν hν k f
  rw [hf] at h
  exact h.symm

/-- An invariant vector orthogonal to all `δ_k ⊗ φ` with bounded invariant `φ` vanishes. -/
theorem eq_zero_of_inner_single_eq_zero {w : TwH ν} (hw : w ∈ invSet ν hν)
    (h : ∀ (φ : Hull c γ → ℂ) (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1) (k : Fin n → ℤ),
      IsInvFn ν φ → ⟪w, lp.single 2 k (fnL2 ν φ hφ hφ1)⟫_ℂ = 0) : w = 0 := by
  classical
  refine lp.ext (funext fun m => ?_)
  show w m = 0
  set f := w m with hfdef
  have hf : koopOp ν hν e0Z f = f := (mem_invSet_iff ν hν w).1 hw m
  set F : Hull c γ → ℂ := ⇑f with hF
  have hFm : Measurable F := (Lp.stronglyMeasurable f).measurable
  have hFinv : ∀ r : ℤ, (F ∘ hullAct c γ (Fin.cons r 0)) =ᵐ[ν] F := fun r =>
    comp_ae_eq_of_koopOp ν hν (koopOp_cons_of_e0 ν hν hf r)
  have hzero : ∀ N : ℕ, ∀ᵐ y ∂ν, ‖F y‖ ≤ N + 1 → F y = 0 := by
    intro N
    set φ : Hull c γ → ℂ := fun y => if ‖F y‖ ≤ N + 1 then F y / ((N : ℂ) + 1) else 0 with hφ
    have hφm : Measurable φ :=
      Measurable.ite (measurableSet_le hFm.norm measurable_const) (hFm.div_const _)
        measurable_const
    have hN : (0 : ℝ) < N + 1 := by positivity
    have hφ1 : ∀ y, ‖φ y‖ ≤ 1 := by
      intro y
      simp only [hφ]
      split_ifs with hy
      · rw [norm_div, show ‖((N : ℂ) + 1)‖ = (N : ℝ) + 1 by
          rw [show ((N : ℂ) + 1) = ((N + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
            Real.norm_of_nonneg hN.le]]
        rw [div_le_one hN]; exact hy
      · simp
    have hinv : IsInvFn ν φ := by
      intro r
      filter_upwards [hFinv r] with y hy
      simp only [Function.comp_apply] at hy ⊢
      simp only [hφ, hy]
    have h1 := h φ hφm hφ1 m hinv
    rw [lp.inner_single_right, L2.inner_def] at h1
    set I : Hull c γ → ℝ := fun y => if ‖F y‖ ≤ N + 1 then ‖F y‖ ^ 2 / (N + 1) else 0 with hI
    have hI0 : ∀ y, 0 ≤ I y := fun y => by
      simp only [hI]; split_ifs <;> positivity
    have hIint : Integrable I ν := by
      refine (integrable_const ((N : ℝ) + 1)).mono'
        ((Measurable.ite (measurableSet_le hFm.norm measurable_const)
          ((hFm.norm.pow_const 2).div_const _) measurable_const).aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (hI0 y)]
      simp only [hI]
      split_ifs with hy
      · rw [div_le_iff₀ hN]
        nlinarith [norm_nonneg (F y)]
      · positivity
    have h2 : ∫ y, (I y : ℂ) ∂ν = 0 := by
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fnL2 ν φ hφm hφ1] with y hy
      rw [hy, RCLike.inner_apply]
      simp only [hI, hφ]
      split_ifs with hyN
      · show ((‖F y‖ ^ 2 / (N + 1) : ℝ) : ℂ) = F y / ((N : ℂ) + 1) * (starRingEnd ℂ) (F y)
        rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      · simp
    rw [integral_complex_ofReal] at h2
    have h3 : ∫ y, I y ∂ν = 0 := by exact_mod_cast h2
    have h4 := (integral_eq_zero_iff_of_nonneg hI0 hIint).1 h3
    filter_upwards [h4] with y hy hyN
    simp only [hI, Pi.zero_apply, ite_eq_left hyN] at hy
    have : ‖F y‖ ^ 2 = 0 := by
      have := div_eq_zero_iff.1 hy
      rcases this with h5 | h5
      · exact h5
      · exact absurd h5 hN.ne'
    rwa [sq_eq_zero_iff, norm_eq_zero] at this
  have hall := ae_all_iff.2 hzero
  have hf0 : F =ᵐ[ν] 0 := by
    filter_upwards [hall] with y hy
    obtain ⟨N, hN⟩ := exists_nat_ge ‖F y‖
    exact hy N (by linarith)
  refine Lp.ext ?_
  filter_upwards [hf0, Lp.coeFn_zero ℂ 2 ν] with y h1 h2
  rw [h2]
  exact h1

theorem invSet_sub {x y : TwH ν} (hx : x ∈ invSet ν hν) (hy : y ∈ invSet ν hν) :
    x - y ∈ invSet ν hν := by
  show twL ν hν e0Z (x - y) = x - y
  rw [map_sub, hx, hy]

set_option maxHeartbeats 1000000 in
/-- `T^* 𝟙 = J (T 𝟙)` for `T` commuting with the right multiplications. -/
theorem adjoint_oneH_eq_twJ {T : TwH ν →L[ℂ] TwH ν}
    (hT : ∀ (φ : Hull c γ → ℂ) (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1) (k : Fin n → ℤ),
      IsInvFn ν φ → T ∘L twR ν φ hφ hφ1 k = twR ν φ hφ hφ1 k ∘L T)
    (h1 : T (oneH ν) ∈ invSet ν hν) (h1' : ContinuousLinearMap.adjoint T (oneH ν) ∈ invSet ν hν) :
    ContinuousLinearMap.adjoint T (oneH ν) = twJ ν hν (T (oneH ν)) := by
  have hzero := eq_zero_of_inner_single_eq_zero ν hν (invSet_sub ν hν h1' (twJ_mem_invSet ν hν h1))
    (fun φ hφ hφ1 k hinv => by
      have e : T (twR ν φ hφ hφ1 k (oneH ν)) = twR ν φ hφ hφ1 k (T (oneH ν)) :=
        congrArg (fun A : TwH ν →L[ℂ] TwH ν => A (oneH ν)) (hT φ hφ hφ1 k hinv)
      have e1 : ⟪ContinuousLinearMap.adjoint T (oneH ν), lp.single 2 k (fnL2 ν φ hφ hφ1)⟫_ℂ =
          ⟪lp.single 2 (-k) (fnL2 ν (daggerFn φ k) (measurable_daggerFn hφ k)
            (norm_daggerFn_le hφ1 k)), T (oneH ν)⟫_ℂ := by
        rw [← twR_oneH, ContinuousLinearMap.adjoint_inner_left, e,
          ← ContinuousLinearMap.adjoint_inner_left, twR_adjoint_oneH]
      have e2 : ⟪twJ ν hν (T (oneH ν)), lp.single 2 k (fnL2 ν φ hφ hφ1)⟫_ℂ =
          ⟪lp.single 2 (-k) (fnL2 ν (daggerFn φ k) (measurable_daggerFn hφ k)
            (norm_daggerFn_le hφ1 k)), T (oneH ν)⟫_ℂ := by
        rw [← twJ_single_dagger ν hν hφ hφ1 k, inner_twJ]
      rw [inner_sub_left, e1, e2, sub_self])
  exact sub_eq_zero.1 hzero

set_option maxHeartbeats 1000000 in
/-- **The `J`-trace identity.** -/
theorem jtrace {P Q : TwH ν →L[ℂ] TwH ν}
    (hP : ∀ (φ : Hull c γ → ℂ) (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1) (k : Fin n → ℤ),
      IsInvFn ν φ → P ∘L twR ν φ hφ hφ1 k = twR ν φ hφ hφ1 k ∘L P)
    (hQ : ∀ (φ : Hull c γ → ℂ) (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1) (k : Fin n → ℤ),
      IsInvFn ν φ → Q ∘L twR ν φ hφ hφ1 k = twR ν φ hφ hφ1 k ∘L Q)
    (hP1 : P (oneH ν) ∈ invSet ν hν) (hP1' : ContinuousLinearMap.adjoint P (oneH ν) ∈ invSet ν hν)
    (hQ1 : Q (oneH ν) ∈ invSet ν hν) (hQ1' : ContinuousLinearMap.adjoint Q (oneH ν) ∈ invSet ν hν) :
    ⟪oneH ν, P (Q (oneH ν))⟫_ℂ = ⟪oneH ν, Q (P (oneH ν))⟫_ℂ := by
  have e1 : ⟪oneH ν, P (Q (oneH ν))⟫_ℂ = ⟪twJ ν hν (P (oneH ν)), Q (oneH ν)⟫_ℂ := by
    rw [← adjoint_oneH_eq_twJ ν hν hP hP1 hP1']
    exact (ContinuousLinearMap.adjoint_inner_left P (Q (oneH ν)) (oneH ν)).symm
  have e2 : ⟪oneH ν, Q (P (oneH ν))⟫_ℂ = ⟪twJ ν hν (Q (oneH ν)), P (oneH ν)⟫_ℂ := by
    rw [← adjoint_oneH_eq_twJ ν hν hQ hQ1 hQ1']
    exact (ContinuousLinearMap.adjoint_inner_left Q (P (oneH ν)) (oneH ν)).symm
  have e3 : ⟪twJ ν hν (P (oneH ν)), Q (oneH ν)⟫_ℂ = ⟪twJ ν hν (Q (oneH ν)), P (oneH ν)⟫_ℂ := by
    conv_lhs => rw [← twJ_twJ ν hν (Q (oneH ν))]
    rw [inner_twJ]
  rw [e1, e2, e3]

/-! ### Eigenfunctions without ergodicity -/

theorem find_eq_of_iff {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (hp : ∃ j, p j)
    (hq : ∃ j, q j) (h : ∀ j, p j ↔ q j) : Nat.find hp = Nat.find hq :=
  le_antisymm (Nat.find_min' hp ((h _).2 (Nat.find_spec hq)))
    (Nat.find_min' hq ((h _).1 (Nat.find_spec hp)))

/-- **Patching eigenfunctions** on their support: for `|λ| = 1` there is a measurable `g` with
`|g| ∈ {0, 1}`, `g ∘ (e₀ ·) = λ g` a.e., and every `λ`-eigenfunction of `U_{e₀}` vanishes a.e. where
`g` vanishes. -/
theorem exists_eigenpatch {lam : ℂ} (hlam : ‖lam‖ = 1) :
    ∃ g : Hull c γ → ℂ, Measurable g ∧ (∀ y, ‖g y‖ ≤ 1) ∧ (∀ y, g y = 0 ∨ ‖g y‖ = 1) ∧
      (∀ᵐ y ∂ν, g (hullAct c γ e0Z y) = lam * g y) ∧
      ∀ f : Lp ℂ 2 ν, koopOp ν hν e0Z f = lam • f → ∀ᵐ y ∂ν, g y = 0 → f y = 0 := by
  classical
  set E : Set (Lp ℂ 2 ν) := {f | koopOp ν hν e0Z f = lam • f} with hE
  have hE0 : (0 : Lp ℂ 2 ν) ∈ E := by
    show koopOp ν hν e0Z 0 = lam • 0
    rw [map_zero, smul_zero]
  have : Nonempty E := ⟨⟨0, hE0⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  set F : ℕ → Hull c γ → ℂ := fun j => ⇑((u j : Lp ℂ 2 ν)) with hF
  have hFm : ∀ j, Measurable (F j) := fun j => (Lp.stronglyMeasurable _).measurable
  set p : ℕ → Hull c γ → Prop := fun j y => F j y ≠ 0 ∨ ∀ i, F i y = 0 with hp
  have hex : ∀ y, ∃ j, p j y := by
    intro y
    by_cases h : ∃ i, F i y ≠ 0
    · obtain ⟨i, hi⟩ := h; exact ⟨i, Or.inl hi⟩
    · push Not at h; exact ⟨0, Or.inr h⟩
  have hpm : ∀ j, MeasurableSet {y | p j y} := by
    intro j
    have : {y | p j y} = {y | F j y ≠ 0} ∪ ⋂ i, {y | F i y = 0} := by
      ext y; simp [hp]
    rw [this]
    exact ((measurableSet_eq_fun (hFm j) measurable_const).compl).union
      (MeasurableSet.iInter fun i => measurableSet_eq_fun (hFm i) measurable_const)
  set G : ℕ → Hull c γ → ℂ := fun j y => F j y / (‖F j y‖ : ℂ) with hG
  have hGm : ∀ j, Measurable (G j) := fun j =>
    (hFm j).div (Complex.continuous_ofReal.measurable.comp (hFm j).norm)
  set g : Hull c γ → ℂ := fun y => G (Nat.find (hex y)) y with hg
  have hgm : Measurable g := Measurable.find hGm hpm hex
  have hG01 : ∀ j y, G j y = 0 ∨ ‖G j y‖ = 1 := by
    intro j y
    by_cases h : F j y = 0
    · left; simp [hG, h]
    · right
      rw [hG, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
  have hg01 : ∀ y, g y = 0 ∨ ‖g y‖ = 1 := fun y => hG01 _ y
  have hg1 : ∀ y, ‖g y‖ ≤ 1 := fun y => by
    rcases hg01 y with h | h
    · rw [h, norm_zero]; exact zero_le_one
    · exact h.le
  have hg0 : ∀ y, g y = 0 → ∀ i, F i y = 0 := by
    intro y hy
    have hspec := Nat.find_spec (hex y)
    rcases hspec with h | h
    · exfalso
      have : ‖g y‖ = 1 := by
        show ‖G (Nat.find (hex y)) y‖ = 1
        rw [hG, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
      rw [hy, norm_zero] at this
      exact zero_ne_one this
    · exact h
  -- equivariance of the representatives
  have hequiv : ∀ᵐ y ∂ν, ∀ i, F i (hullAct c γ e0Z y) = lam * F i y := by
    rw [ae_all_iff]
    intro i
    have h1 := coeFn_koopOp ν hν e0Z (u i : Lp ℂ 2 ν)
    have h2 : koopOp ν hν e0Z (u i : Lp ℂ 2 ν) = lam • (u i : Lp ℂ 2 ν) := (u i).2
    rw [h2] at h1
    filter_upwards [h1, Lp.coeFn_smul lam (u i : Lp ℂ 2 ν)] with y hy1 hy2
    simp only [Function.comp_apply] at hy1
    rw [hF]
    simp only
    rw [← hy1, hy2]
    rfl
  have hlam0 : lam ≠ 0 := by
    intro h; rw [h, norm_zero] at hlam; exact zero_ne_one hlam
  refine ⟨g, hgm, hg1, hg01, ?_, ?_⟩
  · filter_upwards [hequiv] with y hy
    have hiff : ∀ j, p j (hullAct c γ e0Z y) ↔ p j y := by
      intro j
      simp only [hp, hy, mul_eq_zero, hlam0, false_or, ne_eq]
    have hfind : Nat.find (hex (hullAct c γ e0Z y)) = Nat.find (hex y) :=
      find_eq_of_iff _ _ hiff
    show G (Nat.find (hex (hullAct c γ e0Z y))) (hullAct c γ e0Z y) = lam * G (Nat.find (hex y)) y
    rw [hfind]
    simp only [hG, hy, norm_mul, hlam, one_mul]
    ring
  · intro f hf
    have hfE : f ∈ E := hf
    -- a sequence from the dense family converging to `f`
    have hseq : ∀ k : ℕ, ∃ j, dist (u j : Lp ℂ 2 ν) f < 1 / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨j, hj⟩ := (hu.exists_dist_lt (⟨f, hfE⟩ : E) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      exact ⟨j, by rw [Subtype.dist_eq, dist_comm] at hj; exact hj⟩
    choose js hjs using hseq
    have htend : Tendsto (fun k => (u (js k) : Lp ℂ 2 ν)) atTop (𝓝 f) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun k => dist_nonneg) (fun k => (hjs k).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hmeas : TendstoInMeasure ν (fun k => (⇑(u (js k) : Lp ℂ 2 ν))) atTop ⇑f := by
      refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
      exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ f).1 htend
    obtain ⟨ns, -, hns⟩ := hmeas.exists_seq_tendsto_ae
    filter_upwards [hns] with y hy hgy
    have hall := hg0 y hgy
    have : Tendsto (fun i => F (js (ns i)) y) atTop (𝓝 0) := by
      simp only [hall]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hy this

end RieszBases
