module

public import RieszBases.Necessity.JTrace

@[expose] public section

/-!
# The test-vector inequality for the twisted representation

For finitely supported `x = ∑_{p ∈ T} δ_p ⊗ f_p` put `X_t = ∑_p χ_p(t) f_p` for `t ∈ 𝕋^n`. Then
`⟪x, L_k x⟫ = ∫ χ_{k''}(t) ⟪X_t, U_k X_t⟫ dt` and `⟪x, M̃ x⟫ = ∫ ⟪X_t, M X_t⟫ dt`
(`integral_inner_twisted`), so the test-vector inequality for `L` is the average over `t` of the
test-vector inequality for `U` with the modulated coefficients `φ_t(a) = φ(a) χ_{a''}(t)^*`.
It extends to all `x` by density (`test_twRep`).
-/

open MeasureTheory Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

namespace RieszBases

noncomputable local instance instMeasureSpaceUnitAddCircleTT : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsProbabilityMeasureUnitAddCircleTT :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ}

/-! ### Elementary computations on `ℓ²` -/

section Elementary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem inner_single_single [DecidableEq (Fin n → ℤ)] (p q : Fin n → ℤ) (v w : E) :
    ⟪(lp.single 2 p v : lp (fun _ : Fin n → ℤ => E) 2), lp.single 2 q w⟫_ℂ =
      if p = q then ⟪v, w⟫_ℂ else 0 := by
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : p = q
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, inner_zero_right]
    simp [h]

/-- `⟪∑ δ_p ⊗ f_p, Ã (∑ δ_q ⊗ f_q)⟫` for an operator shifting by `k` and acting by `A`. -/
theorem inner_finsupp_shift (T : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → E) (k : Fin n → ℤ)
    (A : E →L[ℂ] E) (Ã : lp (fun _ : Fin n → ℤ => E) 2 →L[ℂ] lp (fun _ : Fin n → ℤ => E) 2)
    (hÃ : ∀ q v, Ã (lp.single 2 q v) = lp.single 2 (q + k) (A v)) :
    ⟪∑ p ∈ T, (lp.single 2 p (f p) : lp (fun _ : Fin n → ℤ => E) 2),
      Ã (∑ q ∈ T, lp.single 2 q (f q))⟫_ℂ =
      ∑ p ∈ T, ∑ q ∈ T, if p = q + k then ⟪f p, A (f q)⟫_ℂ else 0 := by
  classical
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hÃ, inner_single_single]

end Elementary

/-! ### Averaging over the torus -/

section Torus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `X_t = ∑_p χ_p(t) f_p`. -/
noncomputable def twX (T : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → E) (t : UnitAddTorus (Fin n)) :
    E := ∑ p ∈ T, mFourier p t • f p

theorem inner_twX (T : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → E) (A : E →L[ℂ] E)
    (t : UnitAddTorus (Fin n)) :
    ⟪twX T f t, A (twX T f t)⟫_ℂ =
      ∑ p ∈ T, ∑ q ∈ T, conj (mFourier p t) * mFourier q t * ⟪f p, A (f q)⟫_ℂ := by
  rw [twX, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right]
  ring

theorem continuous_inner_twX (T : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → E) (A : E →L[ℂ] E) :
    Continuous fun t => ⟪twX T f t, A (twX T f t)⟫_ℂ := by
  simp_rw [inner_twX]
  fun_prop

theorem integral_mFourier_mul_conj_mul (k p q : Fin n → ℤ) :
    ∫ t, mFourier k t * (conj (mFourier p t) * mFourier q t) =
      if p = q + k then 1 else 0 := by
  have e : ∀ t, mFourier k t * (conj (mFourier p t) * mFourier q t) = mFourier (k - p + q) t := by
    intro t
    rw [← mFourier_neg, mul_comm (mFourier (-p) t), ← mul_assoc, ← mFourier_add, ← mFourier_add]
    ring_nf
  simp_rw [e]
  rw [integral_mFourier]
  congr 1
  apply propext
  constructor
  · intro h
    have : p = q + k := by
      have := congrArg (fun z => z + p) h
      simp only [zero_add] at this
      rw [← this]; abel
    exact this
  · intro h; rw [h]; abel

/-- **Averaging identity.** -/
theorem integral_inner_twisted (T : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → E) (k : Fin n → ℤ)
    (A : E →L[ℂ] E) :
    ∫ t, mFourier k t * ⟪twX T f t, A (twX T f t)⟫_ℂ =
      ∑ p ∈ T, ∑ q ∈ T, if p = q + k then ⟪f p, A (f q)⟫_ℂ else 0 := by
  simp_rw [inner_twX, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun q _ => ?_
      have e : ∀ t, mFourier k t * (conj (mFourier p t) * mFourier q t * ⟪f p, A (f q)⟫_ℂ) =
          (mFourier k t * (conj (mFourier p t) * mFourier q t)) * ⟪f p, A (f q)⟫_ℂ := by
        intro t; ring
      simp_rw [e]
      rw [integral_mul_const, integral_mFourier_mul_conj_mul]
      split_ifs <;> simp
    · intro q _
      exact integrable_continuous_torus (by fun_prop)
  · intro p _
    exact integrable_finsetSum _ fun q _ => integrable_continuous_torus (by fun_prop)

end Torus

/-! ### The test-vector inequality -/

section Test

variable {c : (Fin (n + 1) → ℤ) → ℂ} {γ : ℝ} (ν : Measure (Hull c γ))
  [IsProbabilityMeasure ν] (hν : ∀ k, MeasurePreserving (hullAct c γ k) ν ν)

theorem twL_single (a : Fin (n + 1) → ℤ) (q : Fin n → ℤ) (v : Lp ℂ 2 ν) :
    twL ν hν a (lp.single 2 q v) = lp.single 2 (q + Fin.tail a) (koopOp ν hν a v) := by
  classical
  rw [twL, lpTwist_single]
  simp only [Equiv.subRight_symm_apply]
  rfl

omit [IsProbabilityMeasure ν] in
theorem twM_single (q : Fin n → ℤ) (v : Lp ℂ 2 ν) :
    twM ν (lp.single 2 q v) = lp.single 2 (q + 0) (hullProj ν v) := by
  classical
  rw [add_zero]
  refine lp.ext (funext fun m => ?_)
  rw [twM_apply, lp.single_apply, lp.single_apply]
  by_cases h : m = q
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- The Toeplitz form of a family of vectors. -/
noncomputable def toepTw {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset (Fin (n + 1) → ℤ)) (φ : (Fin (n + 1) → ℤ) → ℂ) (A : (Fin (n + 1) → ℤ) → H →L[ℂ] H)
    (B : H →L[ℂ] H) (x : H) : ℂ :=
  ∑ m ∈ S, ∑ k ∈ S, conj (φ m) * φ k * c (k - m) * ⟪x, A (m - k) x⟫_ℂ -
    ((∑ k ∈ S, ‖φ k‖ ^ 2 : ℝ) : ℂ) * ⟪x, B x⟫_ℂ

theorem continuous_toepTw {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset (Fin (n + 1) → ℤ)) (φ : (Fin (n + 1) → ℤ) → ℂ) (A : (Fin (n + 1) → ℤ) → H →L[ℂ] H)
    (B : H →L[ℂ] H) : Continuous (toepTw (c := c) S φ A B) := by
  unfold toepTw
  refine Continuous.sub (continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun k _ =>
    continuous_const.mul (continuous_id.inner ((A (m - k)).continuous))) ?_
  exact continuous_const.mul (continuous_id.inner B.continuous)

end Test

/-! ### Arbitrarily many untwisted coordinates

The argument for one normal direction works for any additive index map.
In particular, deleting the first two coordinates gives the lattice input
for the two-dimensional suspension in Proposition 11.3.
-/

namespace HullTwist

variable {m : ℕ} {c : (Fin (m + 1) → ℤ) → ℂ} {γ : ℝ} (ν : Measure (Hull c γ))
  [IsProbabilityMeasure ν] (hν : ∀ k, MeasurePreserving (hullAct c γ k) ν ν)
  (π : (Fin (m + 1) → ℤ) →+ (Fin n → ℤ))

noncomputable abbrev Space (n : ℕ) := lp (fun _ : Fin n → ℤ => Lp ℂ 2 ν) 2

instance : TopologicalSpace.SeparableSpace (Space ν n) := separableSpace_lp

noncomputable def shift (k : Fin (m + 1) → ℤ) : Space ν n →L[ℂ] Space ν n :=
  lpTwist (Equiv.subRight (π k)) (fun _ => (koopman ν hν).S k)
    (fun _ v => ((koopman ν hν).norm_map k v).le)

theorem shift_apply (k : Fin (m + 1) → ℤ) (x : Space ν n) (i : Fin n → ℤ) :
    shift ν hν π k x i = koopOp ν hν k (x (i - π k)) := rfl

noncomputable def rep : UnitaryRepZd (m + 1) (Space ν n) where
  S := shift ν hν π
  map_zero := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun i => ?_)
    show shift ν hν π 0 x i = x i
    rw [shift_apply, map_zero, sub_zero, ← koopman_S ν hν, (koopman ν hν).map_zero]
    rfl
  map_add k l := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun i => ?_)
    show koopOp ν hν (k + l) (x (i - π (k + l))) =
      koopOp ν hν k (koopOp ν hν l (x (i - π k - π l)))
    rw [map_add, sub_add_eq_sub_sub, ← koopman_S ν hν, ← koopman_S ν hν, ← koopman_S ν hν,
      (koopman ν hν).map_add]
    rfl
  norm_map k x := norm_lpTwist _ _ (fun _ v => (koopman ν hν).norm_map k v) x

noncomputable def occ (n : ℕ) : Space ν n →L[ℂ] Space ν n :=
  lpTwist (Equiv.refl _) (fun _ => hullProj ν) (fun _ v => norm_indL2_le _ v)

omit [IsProbabilityMeasure ν] in
theorem occ_apply (x : Space ν n) (i : Fin n → ℤ) : occ ν n x i = hullProj ν (x i) := rfl

theorem shift_single (a : Fin (m + 1) → ℤ) (q : Fin n → ℤ) (v : Lp ℂ 2 ν) :
    shift ν hν π a (lp.single 2 q v) = lp.single 2 (q + π a) (koopOp ν hν a v) := by
  classical
  rw [shift, lpTwist_single]
  simp only [Equiv.subRight_symm_apply]
  rfl

omit [IsProbabilityMeasure ν] in
theorem occ_single (q : Fin n → ℤ) (v : Lp ℂ 2 ν) :
    occ ν n (lp.single 2 q v) = lp.single 2 (q + 0) (hullProj ν v) := by
  classical
  rw [add_zero]
  refine lp.ext (funext fun m => ?_)
  rw [occ_apply, lp.single_apply, lp.single_apply]
  by_cases h : m = q
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- **Test-vector inequality for finitely supported vectors.** -/
theorem test_twRep_finsupp
    (hU : ∀ (S : Finset (Fin (m + 1) → ℤ)) (φ : (Fin (m + 1) → ℤ) → ℂ) (f : Lp ℂ 2 ν),
      ‖toepTw (c := c) S φ (koopOp ν hν) (hullProj ν) f‖ ≤
        γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ‖f‖ ^ 2)
    (S : Finset (Fin (m + 1) → ℤ)) (φ : (Fin (m + 1) → ℤ) → ℂ) (T : Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → Lp ℂ 2 ν) :
    ‖toepTw (c := c) S φ (shift ν hν π) (occ ν n) (∑ p ∈ T, lp.single 2 p (f p))‖ ≤
      γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ‖(∑ p ∈ T, lp.single 2 p (f p) : Space ν n)‖ ^ 2 := by
  classical
  set x : Space ν n := ∑ p ∈ T, lp.single 2 p (f p) with hx
  set X := twX T f with hX
  set φt : UnitAddTorus (Fin n) → (Fin (m + 1) → ℤ) → ℂ :=
    fun t a => φ a * conj (mFourier (π a) t) with hφt
  have hnorm_φt : ∀ t, ∑ k ∈ S, ‖φt t k‖ ^ 2 = ∑ k ∈ S, ‖φ k‖ ^ 2 := by
    intro t
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hφt, norm_mFourier_apply]
  -- averaging identities
  have hL : ∀ a, ⟪x, shift ν hν π a x⟫_ℂ =
      ∫ t, mFourier (π a) t * ⟪X t, koopOp ν hν a (X t)⟫_ℂ := by
    intro a
    rw [hx, inner_finsupp_shift T f (π a) (koopOp ν hν a) (shift ν hν π a)
      (shift_single ν hν π a), integral_inner_twisted]
  have hM : ⟪x, occ ν n x⟫_ℂ = ∫ t, ⟪X t, hullProj ν (X t)⟫_ℂ := by
    rw [hx, inner_finsupp_shift T f 0 (hullProj ν) (occ ν n) (occ_single ν)]
    rw [← integral_inner_twisted T f 0 (hullProj ν)]
    simp [mFourier_zero]
    rfl
  have hN : ‖x‖ ^ 2 = ∫ t, ‖X t‖ ^ 2 := by
    have h1 : ⟪x, (ContinuousLinearMap.id ℂ (Space ν n)) x⟫_ℂ =
        ∫ t, ⟪X t, (ContinuousLinearMap.id ℂ (Lp ℂ 2 ν)) (X t)⟫_ℂ := by
      rw [hx, inner_finsupp_shift T f 0 (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
        (fun q v => by simp)]
      rw [← integral_inner_twisted T f 0 (ContinuousLinearMap.id ℂ _)]
      simp [mFourier_zero]
      rfl
    have h3 : ∀ y : Lp ℂ 2 ν, ⟪y, (ContinuousLinearMap.id ℂ (Lp ℂ 2 ν)) y⟫_ℂ =
        ((‖y‖ ^ 2 : ℝ) : ℂ) := fun y => by
      rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]; simp
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h1
    simp_rw [h3] at h1
    rw [integral_complex_ofReal] at h1
    have h4 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ((∫ t, ‖X t‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h1]; simp
    exact Complex.ofReal_injective h4
  -- the integrand
  set Δ : UnitAddTorus (Fin n) → ℂ := fun t => toepTw (c := c) S (φt t) (koopOp ν hν) (hullProj ν) (X t)
    with hΔ
  have hΔbound : ∀ t, ‖Δ t‖ ≤ γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ‖X t‖ ^ 2 := by
    intro t
    have := hU S (φt t) (X t)
    rwa [hnorm_φt] at this
  have hXcont : Continuous X := by
    rw [hX]; unfold twX; fun_prop
  have hΔcont : Continuous Δ := by
    simp only [hΔ, toepTw, hφt]
    fun_prop
  have hint : ∀ {g : UnitAddTorus (Fin n) → ℂ}, Continuous g → Integrable g :=
    fun hg => integrable_continuous_torus hg
  -- the main identity
  have hΔeq : Δ = fun t => (∑ m ∈ S, ∑ k ∈ S, conj (φ m) * φ k * c (k - m) *
      (mFourier (π (m - k)) t * ⟪X t, koopOp ν hν (m - k) (X t)⟫_ℂ)) -
      ((∑ k ∈ S, ‖φ k‖ ^ 2 : ℝ) : ℂ) * ⟪X t, hullProj ν (X t)⟫_ℂ := by
    funext t
    simp only [hΔ, toepTw, hnorm_φt]
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hφt, map_mul, Complex.conj_conj]
    have e : mFourier (π (m - k)) t =
        mFourier (π m) t * conj (mFourier (π k) t) := by
      rw [← mFourier_neg, ← mFourier_add]
      rw [map_sub, sub_eq_add_neg]
    rw [e]
    ring
  have hid : toepTw (c := c) S φ (shift ν hν π) (occ ν n) x = ∫ t, Δ t := by
    rw [hΔeq, integral_sub (hint (by fun_prop)) (hint (by fun_prop)), integral_const_mul,
      integral_finsetSum _ fun m _ => integrable_finsetSum _ fun k _ => hint (by fun_prop)]
    simp only [toepTw, hL, hM]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun k _ => hint (by fun_prop)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
  rw [hid, hN]
  calc ‖∫ t, Δ t‖ ≤ ∫ t, ‖Δ t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ‖X t‖ ^ 2 :=
        integral_mono (hint hΔcont).norm
          ((continuous_const.mul (hXcont.norm.pow 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) hΔbound
    _ = γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ∫ t, ‖X t‖ ^ 2 := integral_const_mul _ _

/-- **Test-vector inequality for the twisted representation.** -/
theorem test_twRep
    (hU : ∀ (S : Finset (Fin (m + 1) → ℤ)) (φ : (Fin (m + 1) → ℤ) → ℂ) (f : Lp ℂ 2 ν),
      ‖toepTw (c := c) S φ (koopOp ν hν) (hullProj ν) f‖ ≤
        γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ‖f‖ ^ 2)
    (S : Finset (Fin (m + 1) → ℤ)) (φ : (Fin (m + 1) → ℤ) → ℂ) (x : Space ν n) :
    ‖toepTw (c := c) S φ (shift ν hν π) (occ ν n) x‖ ≤ γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ‖x‖ ^ 2 := by
  classical
  set C : Set (Space ν n) := {y | ‖toepTw (c := c) S φ (shift ν hν π) (occ ν n) y‖ ≤
    γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ‖y‖ ^ 2} with hC
  have hCc : IsClosed C :=
    isClosed_le (continuous_toepTw S φ _ _).norm (continuous_const.mul (continuous_norm.pow 2))
  have hsum := lp.hasSum_single (p := 2) (by norm_num) x
  refine hCc.mem_of_tendsto hsum (Eventually.of_forall fun T => ?_)
  exact test_twRep_finsupp ν hν π hU S φ T (fun p => x p)

omit [IsProbabilityMeasure ν] in
theorem inner_occ_left (x y : Space ν n) : ⟪occ ν n x, y⟫_ℂ = ⟪x, occ ν n y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext m
  rw [occ_apply, occ_apply, hullProj]
  exact inner_indL2_left (μ := ν) (B := zeroSet c γ) (measurableSet_coord 0) _ _

omit [IsProbabilityMeasure ν] in
theorem isStarProjection_occ : IsStarProjection (occ ν n) where
  isIdempotentElem := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun m => ?_)
    show occ ν n (occ ν n x) m = occ ν n x m
    rw [occ_apply, occ_apply, hullProj]
    have h := indL2_indL2 (μ := ν) (B := zeroSet c γ) (C := zeroSet c γ)
      (measurableSet_coord 0) (measurableSet_coord 0) (x m)
    rwa [Set.inter_self] at h
  isSelfAdjoint := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y =>
    inner_occ_left ν x y

/-- Fiber estimate with any additive index map. -/
theorem fiber {K : Set (UnitAddTorus (Fin (m + 1)))} (hK : MeasurableSet K)
    {δ : ℝ} (hδ : 0 ≤ δ) (ρ : Measure (Hull (fourierCoeffSet K) δ)) [IsProbabilityMeasure ρ]
    (hρ : ∀ k, MeasurePreserving (hullAct (fourierCoeffSet K) δ k) ρ ρ)
    (p : (Fin (m + 1) → ℤ) →+ (Fin n → ℤ)) :
    ∀ᵐ s, ‖(rep ρ hρ p).spec {θ | s + θ ∈ K} - occ ρ n‖ ≤ δ := by
  exact ae_norm_spec_sub_le (rep ρ hρ p) hK (isStarProjection_occ (n := n) ρ).isSelfAdjoint hδ
    (fun S φ x => test_twRep ρ hρ p (hull_test ρ hρ) S φ x)

/-- Keep the (h,r) directions untwisted. -/
def ridgeIndex : (Fin (n + 2) → ℤ) →+ (Fin n → ℤ) where
  toFun k := Fin.tail (Fin.tail k)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ridge_fiber {K : Set (UnitAddTorus (Fin (n + 2)))} (hK : MeasurableSet K)
    {δ : ℝ} (hδ : 0 ≤ δ) (ρ : Measure (Hull (fourierCoeffSet K) δ)) [IsProbabilityMeasure ρ]
    (hρ : ∀ k, MeasurePreserving (hullAct (fourierCoeffSet K) δ k) ρ ρ) :
    ∀ᵐ s, ‖(rep ρ hρ ridgeIndex).spec {θ | s + θ ∈ K} - occ ρ n‖ ≤ δ :=
  fiber hK hδ ρ hρ ridgeIndex

end HullTwist

section Test

variable {c : (Fin (n + 1) → ℤ) → ℂ} {γ : ℝ} (ν : Measure (Hull c γ))
  [IsProbabilityMeasure ν] (hν : ∀ k, MeasurePreserving (hullAct c γ k) ν ν)

private def tailIndex : (Fin (n + 1) → ℤ) →+ (Fin n → ℤ) where
  toFun k := Fin.tail k
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **Test-vector inequality for finitely supported vectors.** -/
theorem test_twRep_finsupp
    (hU : ∀ (S : Finset (Fin (n + 1) → ℤ)) (φ : (Fin (n + 1) → ℤ) → ℂ) (f : Lp ℂ 2 ν),
      ‖toepTw (c := c) S φ (koopOp ν hν) (hullProj ν) f‖ ≤
        γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ‖f‖ ^ 2)
    (S : Finset (Fin (n + 1) → ℤ)) (φ : (Fin (n + 1) → ℤ) → ℂ) (T : Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → Lp ℂ 2 ν) :
    ‖toepTw (c := c) S φ (twL ν hν) (twM ν) (∑ p ∈ T, lp.single 2 p (f p))‖ ≤
      γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ‖(∑ p ∈ T, lp.single 2 p (f p) : TwH ν)‖ ^ 2 :=
  HullTwist.test_twRep_finsupp ν hν tailIndex hU S φ T f

/-- **Test-vector inequality for the twisted representation.** -/
theorem test_twRep
    (hU : ∀ (S : Finset (Fin (n + 1) → ℤ)) (φ : (Fin (n + 1) → ℤ) → ℂ) (f : Lp ℂ 2 ν),
      ‖toepTw (c := c) S φ (koopOp ν hν) (hullProj ν) f‖ ≤
        γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ‖f‖ ^ 2)
    (S : Finset (Fin (n + 1) → ℤ)) (φ : (Fin (n + 1) → ℤ) → ℂ) (x : TwH ν) :
    ‖toepTw (c := c) S φ (twL ν hν) (twM ν) x‖ ≤ γ * (∑ k ∈ S, ‖φ k‖ ^ 2) * ‖x‖ ^ 2 :=
  HullTwist.test_twRep ν hν tailIndex hU S φ x

omit [IsProbabilityMeasure ν] in
theorem inner_twM_left (x y : TwH ν) : ⟪twM ν x, y⟫_ℂ = ⟪x, twM ν y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext m
  rw [twM_apply, twM_apply, hullProj]
  exact inner_indL2_left (μ := ν) (B := zeroSet c γ) (measurableSet_coord 0) _ _

omit [IsProbabilityMeasure ν] in
theorem isStarProjection_twM : IsStarProjection (twM ν) where
  isIdempotentElem := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun m => ?_)
    show twM ν (twM ν x) m = twM ν x m
    rw [twM_apply, twM_apply, hullProj]
    have h := indL2_indL2 (μ := ν) (B := zeroSet c γ) (C := zeroSet c γ)
      (measurableSet_coord 0) (measurableSet_coord 0) (x m)
    rwa [Set.inter_self] at h
  isSelfAdjoint := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y =>
    inner_twM_left ν x y

end Test

end RieszBases
