module

public import RieszBases.Toolkit.Kato

@[expose] public section

/-!
# The exchange lemma without square roots

Let `I, E, E', M` be orthogonal projections with `I E = I E' = 0` and
`‖I + E - M‖ ≤ γ`, `‖I + E' - M‖ ≤ γ`, `γ < 1`. Then there are bounded operators `J₀` and `B⁻¹` with
`J₀ = E' J₀ E`, `E B⁻¹ = B⁻¹ E`, `B⁻¹ J₀^* J₀ = E` and `J₀ B⁻¹ J₀^* = E'`; every `R` such that `R` and
`R^*` commute with `I, E, E', M` commutes with `J₀`, `J₀^*` and `B⁻¹` (`exchange`).

`exists_inverse_of_coercive`: a self-adjoint operator with `⟪x, A x⟫ ≥ c ‖x‖²`, `c > 0`, is
invertible.
-/

open Filter Topology
open scoped InnerProductSpace

namespace RieszBases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A coercive self-adjoint operator is invertible. -/
theorem exists_inverse_of_coercive {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ) :
    ∃ B : H →L[ℂ] H, A * B = 1 ∧ B * A = 1 := by
  have hbelow : ∀ x, c * ‖x‖ ≤ ‖A x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 := h x
    have h2 : RCLike.re ⟪x, A x⟫_ℂ ≤ ‖x‖ * ‖A x‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith
  have hker : LinearMap.ker (A : H →ₗ[ℂ] H) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    have := hbelow x
    rw [show (A : H →ₗ[ℂ] H) x = A x from rfl] at hx
    rw [hx, norm_zero] at this
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg _))
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) A := by
    refine A.antilipschitz_of_bound (K := Real.toNNReal c⁻¹) fun x => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), inv_mul_eq_div, le_div_iff₀ hc]
    linarith [hbelow x]
  have hclosed : IsClosed (Set.range A) := hanti.isClosed_range A.uniformContinuous
  have hrange : LinearMap.range (A : H →ₗ[ℂ] H) = ⊤ := by
    set K := LinearMap.range (A : H →ₗ[ℂ] H) with hK
    have hKc : IsClosed (K : Set H) := by rw [hK, LinearMap.coe_range]; exact hclosed
    have : CompleteSpace K := hKc.completeSpace_coe
    refine (Submodule.orthogonal_eq_bot_iff).1 ?_
    refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    have h1 : ⟪A y, y⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ y) hy
    have h2 := h y
    rw [← ContinuousLinearMap.adjoint_inner_left, hA.adjoint_eq, h1] at h2
    · simp only [map_zero] at h2
      have h3 : ‖y‖ ^ 2 ≤ 0 := by
        by_contra hcon; push Not at hcon; nlinarith [mul_pos hc hcon]
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _)))
  set e := ContinuousLinearEquiv.ofBijective A hker hrange with he
  refine ⟨(e.symm : H →L[ℂ] H), ?_, ?_⟩
  · ext y
    show A (e.symm y) = y
    exact e.apply_symm_apply y
  · ext y
    show e.symm (A y) = y
    exact e.symm_apply_apply y

theorem isSelfAdjoint_of_inverse {B Binv : H →L[ℂ] H} (hB : IsSelfAdjoint B) (h1 : B * Binv = 1) :
    IsSelfAdjoint Binv := by
  have hs : star Binv * B = 1 := by
    have := congrArg star h1
    rwa [star_mul, hB.star_eq, star_one] at this
  show star Binv = Binv
  calc star Binv = star Binv * (B * Binv) := by rw [h1, mul_one]
    _ = (star Binv * B) * Binv := by rw [mul_assoc]
    _ = Binv := by rw [hs, one_mul]

theorem commute_of_inverse {M₀ : Type*} [Monoid M₀] {R A Ainv : M₀} (h : Commute R A)
    (h1 : A * Ainv = 1) (h2 : Ainv * A = 1) : Commute R Ainv := by
  show R * Ainv = Ainv * R
  calc R * Ainv = (Ainv * A) * R * Ainv := by rw [h2, one_mul]
    _ = Ainv * (R * A) * Ainv := by rw [h.eq]; simp only [mul_assoc]
    _ = Ainv * R * (A * Ainv) := by simp only [mul_assoc]
    _ = Ainv * R := by rw [h1, mul_one]

theorem sp_inner_self {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) :
    ⟪x, P x⟫_ℂ = ((‖P x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ⟪x, P x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
    conv_lhs => rw [← Kato.apply_apply hP x]
    exact (Kato.inner_apply_left hP x (P x)).symm
  rw [h1, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem sp_pyth {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have h0 : ⟪P x, x - P x⟫_ℂ = 0 := by
    rw [inner_sub_right, Kato.inner_apply_left hP x x, Kato.inner_apply_left hP x (P x),
      Kato.apply_apply hP, sub_self]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) (x - P x) h0
  rw [add_sub_cancel] at this
  rw [sq, sq, sq, this]

omit [CompleteSpace H] in
theorem norm_le_norm_sub_of_inner_eq_zero {y a : H} (h : ⟪y, a⟫_ℂ = 0) : ‖y‖ ≤ ‖y - a‖ := by
  have h1 := norm_sub_sq (𝕜 := ℂ) y a
  rw [h, map_zero, mul_zero, sub_zero] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h1]; nlinarith [sq_nonneg ‖a‖])

omit [CompleteSpace H] in
theorem sp_apply_eq_zero {P Q : H →L[ℂ] H} (hPQ : P * Q = 0) {x : H} (hx : Q x = x) : P x = 0 := by
  rw [← hx]
  have := congrArg (fun T : H →L[ℂ] H => T x) hPQ
  simpa using this

/-- Explicit formula for the exchange, including the two complementary
inverses used to compare exchanges in the norm-closed operator algebra. -/
theorem exchange_explicit {I E E' M : H →L[ℂ] H} (hI : IsStarProjection I) (hE : IsStarProjection E)
    (hE' : IsStarProjection E') (hM : IsStarProjection M) (hIE : I * E = 0) (hIE' : I * E' = 0)
    {γ : ℝ} (hγ : γ < 1) (hS : ‖I + E - M‖ ≤ γ) (hS' : ‖I + E' - M‖ ≤ γ) :
    ∃ J₀ Binv : H →L[ℂ] H, E' * J₀ * E = J₀ ∧ IsSelfAdjoint Binv ∧ Binv * E = E * Binv ∧
      Binv * (star J₀ * J₀) = E ∧ J₀ * Binv * star J₀ = E' ∧
      ((star J₀ * J₀ + 1 - E) * Binv = 1 ∧ Binv * (star J₀ * J₀ + 1 - E) = 1 ∧
      ∃ Ainv : H →L[ℂ] H,
        ((I + E') * M * (I + E') + 1 - (I + E')) * Ainv = 1 ∧
        Ainv * ((I + E') * M * (I + E') + 1 - (I + E')) = 1 ∧
        J₀ = E' * (Ainv * (I + E') * M * (I + E)) * E) ∧
    ∀ R : H →L[ℂ] H, Commute R I → Commute R E → Commute R E' → Commute R M →
        Commute R J₀ ∧ Commute R (star J₀) ∧ Commute R Binv := by
  have hsa : ∀ {P : H →L[ℂ] H}, IsStarProjection P → star P = P :=
    fun h => h.isSelfAdjoint.star_eq
  have happ : ∀ (T U : H →L[ℂ] H) (x : H), (T * U) x = T (U x) := fun _ _ _ => rfl
  have hEI : E * I = 0 := by
    have := congrArg star hIE
    rwa [star_mul, hsa hE, hsa hI, star_zero] at this
  have hE'I : E' * I = 0 := by
    have := congrArg star hIE'
    rwa [star_mul, hsa hE', hsa hI, star_zero] at this
  have hII : I * I = I := hI.isIdempotentElem.eq
  have hEE : E * E = E := hE.isIdempotentElem.eq
  have hE'E' : E' * E' = E' := hE'.isIdempotentElem.eq
  obtain ⟨S, hSdef⟩ : ∃ S, S = I + E := ⟨_, rfl⟩
  obtain ⟨S', hS'def⟩ : ∃ S', S' = I + E' := ⟨_, rfl⟩
  rw [← hSdef] at hS
  rw [← hS'def] at hS'
  have hSp : IsStarProjection S := hSdef ▸ hI.add hE hIE
  have hS'p : IsStarProjection S' := hS'def ▸ hI.add hE' hIE'
  have hSI : S * I = I := by rw [hSdef, add_mul, hII, hEI, add_zero]
  have hS'I : S' * I = I := by rw [hS'def, add_mul, hII, hE'I, add_zero]
  have hS'S' : S' * S' = S' := hS'p.isIdempotentElem.eq
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans hS
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - γ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  -- Kato bounds
  have hMS : ∀ x, S x = x → δ * ‖x‖ ≤ ‖M x‖ := fun x hx =>
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      (Kato.norm_apply_ge (M := M) hx)
  have hS'M : ∀ m, M m = m → δ * ‖m‖ ≤ ‖S' m‖ := fun m hm =>
    le_trans (mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; linarith) (norm_nonneg _))
      (Kato.norm_apply_ge (M := S') hm)
  have hMS' : ∀ x, S' x = x → δ * ‖x‖ ≤ ‖M x‖ := fun x hx =>
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      (Kato.norm_apply_ge (M := M) hx)
  have hsurj : ∀ z, M z = z → ∃ x, S x = x ∧ M x = z := fun z hz =>
    Kato.exists_apply_eq_of_norm_sub_lt_one hSp hM (lt_of_le_of_lt hS hγ) hz
  -- the operator `A`
  obtain ⟨A, hAdef⟩ : ∃ A : H →L[ℂ] H, A = S' * M * S' + 1 - S' := ⟨_, rfl⟩
  have hAx : ∀ x, A x = S' (M (S' x)) + x - S' x := fun x => by rw [hAdef]; rfl
  have hAsa : IsSelfAdjoint A := by
    rw [hAdef]
    refine ((?_ : IsSelfAdjoint (S' * M * S')).add (IsSelfAdjoint.one _)).sub hS'p.isSelfAdjoint
    show star (S' * M * S') = S' * M * S'
    rw [star_mul, star_mul, hsa hS'p, hsa hM, mul_assoc]
  have hAco : ∀ x, δ ^ 2 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ := by
    intro x
    have e1 : ⟪x, S' (M (S' x))⟫_ℂ = ((‖M (S' x)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Kato.inner_apply_left hS'p, sp_inner_self hM]
    have e2 : ⟪x, x - S' x⟫_ℂ = ((‖x - S' x‖ ^ 2 : ℝ) : ℂ) := by
      have := sp_inner_self hS'p.one_sub x
      have e : (1 - S') x = x - S' x := rfl
      rwa [e] at this
    have h1 : ⟪x, A x⟫_ℂ = ((‖M (S' x)‖ ^ 2 + ‖x - S' x‖ ^ 2 : ℝ) : ℂ) := by
      rw [hAx, add_sub_assoc, inner_add_right, e1, e2]
      push_cast
      ring
    rw [h1, RCLike.re_to_complex, Complex.ofReal_re]
    have h2 := hMS' (S' x) (Kato.apply_apply hS'p x)
    have h3 := sp_pyth hS'p x
    have h4 : (δ * ‖S' x‖) ^ 2 ≤ ‖M (S' x)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have h5 : δ ^ 2 * ‖x - S' x‖ ^ 2 ≤ ‖x - S' x‖ ^ 2 :=
      mul_le_of_le_one_left (by positivity) (by nlinarith)
    rw [h3]
    nlinarith [h4, h5]
  obtain ⟨Ainv, hAAi, hAiA⟩ := exists_inverse_of_coercive hAsa (pow_pos hδ0 2) hAco
  have hAinv : ∀ w, Ainv (A w) = w := fun w => by rw [← happ, hAiA]; rfl
  have hAS' : A * S' = S' * M * S' := by
    calc A * S' = S' * M * (S' * S') + S' - S' * S' := by rw [hAdef]; noncomm_ring
      _ = S' * M * S' := by rw [hS'S']; abel
  have hS'A : S' * A = S' * M * S' := by
    calc S' * A = (S' * S') * M * S' + S' - S' * S' := by rw [hAdef]; noncomm_ring
      _ = S' * M * S' := by rw [hS'S']; abel
  have hAiS' : Commute S' Ainv :=
    commute_of_inverse (show Commute S' A from hS'A.trans hAS'.symm) hAAi hAiA
  -- the operator `Θ`
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : H →L[ℂ] H, Θ = Ainv * S' * M * S := ⟨_, rfl⟩
  have hS'Θ : S' * Θ = Θ := by
    calc S' * Θ = (S' * Ainv) * S' * M * S := by rw [hΘdef]; noncomm_ring
      _ = Ainv * (S' * S') * M * S := by rw [hAiS'.eq]; noncomm_ring
      _ = Θ := by rw [hS'S', hΘdef]
  have hΘI : Θ * I = I := by
    have hAI : A * I = S' * M * I := by
      calc A * I = S' * M * (S' * I) + I - S' * I := by rw [hAdef]; noncomm_ring
        _ = S' * M * I := by rw [hS'I]; abel
    calc Θ * I = Ainv * (S' * M * (S * I)) := by rw [hΘdef]; noncomm_ring
      _ = Ainv * (A * I) := by rw [hSI, hAI]
      _ = I := by rw [← mul_assoc, hAiA, one_mul]
  have hAΘ : A * Θ = S' * M * S := by
    calc A * Θ = (A * Ainv) * S' * M * S := by rw [hΘdef]; noncomm_ring
      _ = S' * M * S := by rw [hAAi, one_mul]
  have hAΘx : ∀ z, S z = z → A (Θ z) = S' (M z) := fun z hz => by
    rw [← happ, hAΘ, happ, happ, hz]
  obtain ⟨C, hC⟩ : ∃ C, C = ‖A‖ + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hΘlow : ∀ z, S z = z → δ ^ 2 * ‖z‖ ≤ C * ‖Θ z‖ := by
    intro z hz
    calc δ ^ 2 * ‖z‖ = δ * (δ * ‖z‖) := by ring
      _ ≤ δ * ‖M z‖ := mul_le_mul_of_nonneg_left (hMS z hz) hδ0.le
      _ ≤ ‖S' (M z)‖ := hS'M (M z) (Kato.apply_apply hM z)
      _ = ‖A (Θ z)‖ := by rw [hAΘx z hz]
      _ ≤ ‖A‖ * ‖Θ z‖ := A.le_opNorm _
      _ ≤ C * ‖Θ z‖ := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (norm_nonneg _)
  have hΘsurj : ∀ y, S' y = y → ∃ x, S x = x ∧ Θ x = y := by
    intro y hy
    obtain ⟨x, hx, hMx⟩ := hsurj (M y) (Kato.apply_apply hM y)
    refine ⟨x, hx, ?_⟩
    have h1 : A (Θ x) = A y := by
      rw [hAΘx x hx, hMx, hAx y, hy, add_sub_cancel_right]
    have := congrArg Ainv h1
    rwa [hAinv, hAinv] at this
  -- the operator `J₀`
  obtain ⟨J₀, hJdef⟩ : ∃ J₀ : H →L[ℂ] H, J₀ = E' * Θ * E := ⟨_, rfl⟩
  have hJE : J₀ * E = J₀ := by rw [hJdef, mul_assoc, hEE]
  have hE'J : E' * J₀ = J₀ := by rw [hJdef, ← mul_assoc, ← mul_assoc, hE'E']
  have hJ1 : E' * J₀ * E = J₀ := by rw [hE'J, hJE]
  have hJx : ∀ y, E y = y → J₀ y = E' (Θ y) := fun y hy => by
    rw [hJdef, happ, happ, hy]
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = δ ^ 2 / C := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have hIx : ∀ x, I x = x → S x = x := fun x hx => by
    rw [← hx, ← happ, hSI]
  have hJlow : ∀ y, E y = y → c₁ * ‖y‖ ≤ ‖J₀ y‖ := by
    intro y hy
    obtain ⟨a, ha⟩ : ∃ a, a = I (Θ y) := ⟨_, rfl⟩
    have hIy : I y = 0 := sp_apply_eq_zero hIE hy
    have hSy : S y = y := by rw [hSdef, add_apply, hIy, hy, zero_add]
    have hIa : I a = a := by rw [ha, Kato.apply_apply hI]
    have hSa : S a = a := hIx a hIa
    have hΘa : Θ a = a := by rw [← hIa, ← happ, hΘI]
    have hΘy : Θ y = a + E' (Θ y) := by
      have h : S' (Θ y) = Θ y := by rw [← happ, hS'Θ]
      have h2 : S' (Θ y) = I (Θ y) + E' (Θ y) := by rw [hS'def]; rfl
      rw [ha, ← h2, h]
    have hdiff : Θ (y - a) = J₀ y := by
      rw [map_sub, hΘa, hJx y hy]
      nth_rewrite 1 [hΘy]
      abel
    have hSdiff : S (y - a) = y - a := by rw [map_sub, hSy, hSa]
    have horth : ⟪y, a⟫_ℂ = 0 := by
      rw [← hIa, ← Kato.inner_apply_left hI, hIy, inner_zero_left]
    have hnorm := norm_le_norm_sub_of_inner_eq_zero horth
    have h := hΘlow (y - a) hSdiff
    rw [hdiff] at h
    rw [hc₁, div_mul_eq_mul_div, div_le_iff₀ hC0]
    calc δ ^ 2 * ‖y‖ ≤ δ ^ 2 * ‖y - a‖ := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ C * ‖J₀ y‖ := h
      _ = ‖J₀ y‖ * C := mul_comm _ _
  have hJsurj : ∀ y, E' y = y → ∃ x, J₀ x = y := by
    intro y hy
    have hS'y : S' y = y := by
      rw [hS'def, add_apply, sp_apply_eq_zero hIE' hy, hy, zero_add]
    obtain ⟨x, hx, hΘx⟩ := hΘsurj y hS'y
    have hx' : E x = x - I x := by
      rw [eq_sub_iff_add_eq, add_comm]
      conv_rhs => rw [← hx]
      rw [hSdef, add_apply]
    have hΘIx : Θ (I x) = I x := by rw [← happ, hΘI]
    refine ⟨E x, ?_⟩
    rw [hJx (E x) (Kato.apply_apply hE x), hx', map_sub, hΘx, hΘIx, map_sub, hy,
      ← happ E' I, hE'I, zero_apply, sub_zero]
  -- the operator `B`
  obtain ⟨B, hBdef⟩ : ∃ B : H →L[ℂ] H, B = star J₀ * J₀ + 1 - E := ⟨_, rfl⟩
  have hBsa : IsSelfAdjoint B := by
    rw [hBdef]
    refine ((?_ : IsSelfAdjoint (star J₀ * J₀)).add (IsSelfAdjoint.one _)).sub hE.isSelfAdjoint
    show star (star J₀ * J₀) = star J₀ * J₀
    rw [star_mul, star_star]
  have hBco : ∀ x, min (c₁ ^ 2) 1 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, B x⟫_ℂ := by
    intro x
    have e1 : ⟪x, (star J₀) (J₀ x)⟫_ℂ = ((‖J₀ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    have e2 : ⟪x, x - E x⟫_ℂ = ((‖x - E x‖ ^ 2 : ℝ) : ℂ) := by
      have := sp_inner_self hE.one_sub x
      have e : (1 - E) x = x - E x := rfl
      rwa [e] at this
    have h1 : ⟪x, B x⟫_ℂ = ((‖J₀ x‖ ^ 2 + ‖x - E x‖ ^ 2 : ℝ) : ℂ) := by
      have hBx : B x = (star J₀) (J₀ x) + (x - E x) := by rw [hBdef, add_sub_assoc]; rfl
      rw [hBx, inner_add_right, e1, e2]
      push_cast
      ring
    rw [h1, RCLike.re_to_complex, Complex.ofReal_re]
    have hJEx : J₀ x = J₀ (E x) := by rw [← happ, hJE]
    have h2 := hJlow (E x) (Kato.apply_apply hE x)
    rw [← hJEx] at h2
    have h3 := sp_pyth hE x
    have h4 : (c₁ * ‖E x‖) ^ 2 ≤ ‖J₀ x‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have hm1 : min (c₁ ^ 2) 1 ≤ c₁ ^ 2 := min_le_left _ _
    have hm2 : min (c₁ ^ 2) 1 ≤ 1 := min_le_right _ _
    have hm0 : 0 ≤ min (c₁ ^ 2) 1 := le_min (by positivity) zero_le_one
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg ‖E x‖),
      mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖x - E x‖)]
  obtain ⟨Binv, hBBi, hBiB⟩ :=
    exists_inverse_of_coercive hBsa (lt_min (pow_pos hc₁0 2) one_pos) hBco
  have hBE : B * E = star J₀ * J₀ := by
    calc B * E = star J₀ * (J₀ * E) + E - E * E := by rw [hBdef]; noncomm_ring
      _ = star J₀ * J₀ := by rw [hJE, hEE, add_sub_cancel_right]
  have hstarJE : E * star J₀ = star J₀ := by
    have := congrArg star hJE
    rwa [star_mul, hsa hE] at this
  have hEB : E * B = star J₀ * J₀ := by
    calc E * B = (E * star J₀) * J₀ + E - E * E := by rw [hBdef]; noncomm_ring
      _ = star J₀ * J₀ := by rw [hstarJE, hEE, add_sub_cancel_right]
  have hBiE : Binv * E = E * Binv :=
    (commute_of_inverse (show Commute E B from hEB.trans hBE.symm) hBBi hBiB).eq.symm
  have hBiJJ : Binv * (star J₀ * J₀) = E := by
    rw [← hBE, ← mul_assoc, hBiB, one_mul]
  have hBisa : IsSelfAdjoint Binv := isSelfAdjoint_of_inverse hBsa hBBi
  have hP' : J₀ * Binv * star J₀ = E' := by
    have hP'J : J₀ * Binv * star J₀ * J₀ = J₀ := by
      calc J₀ * Binv * star J₀ * J₀ = J₀ * (Binv * (star J₀ * J₀)) := by noncomm_ring
        _ = J₀ * E := by rw [hBiJJ]
        _ = J₀ := hJE
    have hstarJE' : star J₀ * E' = star J₀ := by
      have := congrArg star hE'J
      rwa [star_mul, hsa hE'] at this
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨w, hw⟩ := hJsurj (E' x) (Kato.apply_apply hE' x)
    have h1 : (J₀ * Binv * star J₀) (E' x) = E' x := by
      rw [← hw, ← happ, hP'J]
    have h2 : (star J₀) (x - E' x) = 0 := by
      rw [map_sub, ← happ (star J₀) E', hstarJE', sub_self]
    have h3 : (J₀ * Binv * star J₀) (x - E' x) = 0 := by
      rw [happ, h2, map_zero]
    calc (J₀ * Binv * star J₀) x
        = (J₀ * Binv * star J₀) (E' x) + (J₀ * Binv * star J₀) (x - E' x) := by
          rw [← map_add, add_sub_cancel]
      _ = E' x := by rw [h1, h3, add_zero]
  -- commutation
  have hcommJ : ∀ R : H →L[ℂ] H, Commute R I → Commute R E → Commute R E' → Commute R M →
      Commute R J₀ := by
    intro R hRI hRE hRE' hRM
    have hRS : Commute R S := hSdef ▸ hRI.add_right hRE
    have hRS' : Commute R S' := hS'def ▸ hRI.add_right hRE'
    have hRA : Commute R A := hAdef ▸
      (((hRS'.mul_right hRM).mul_right hRS').add_right (Commute.one_right R)).sub_right hRS'
    have hRAi : Commute R Ainv := commute_of_inverse hRA hAAi hAiA
    have hRΘ : Commute R Θ := hΘdef ▸ ((hRAi.mul_right hRS').mul_right hRM).mul_right hRS
    exact hJdef ▸ (hRE'.mul_right hRΘ).mul_right hRE
  refine ⟨J₀, Binv, hJ1, hBisa, hBiE, hBiJJ, hP', ?_, fun R hRI hRE hRE' hRM => ?_⟩
  · rw [← hBdef, ← hS'def, ← hSdef]
    refine ⟨hBBi,hBiB,Ainv,?_,?_,?_⟩
    · rwa [← hAdef]
    · rwa [← hAdef]
    · rw [← hΘdef,hJdef]
  have hJ := hcommJ R hRI hRE hRE' hRM
  have hstar : ∀ {P : H →L[ℂ] H}, IsStarProjection P → Commute R P → Commute (star R) P := by
    intro P hP h
    have := h.star_star
    rwa [hsa hP] at this
  have hJs : Commute R (star J₀) := by
    have := (hcommJ (star R) (hstar hI hRI) (hstar hE hRE) (hstar hE' hRE')
      (hstar hM hRM)).star_star
    rwa [star_star] at this
  have hRB : Commute R B :=
    hBdef ▸ ((hJs.mul_right hJ).add_right (Commute.one_right R)).sub_right hRE
  exact ⟨hJ, hJs, commute_of_inverse hRB hBBi hBiB⟩

/-- **Lemma 9.2 without square roots.** -/
theorem exchange {I E E' M : H →L[ℂ] H} (hI : IsStarProjection I) (hE : IsStarProjection E)
    (hE' : IsStarProjection E') (hM : IsStarProjection M) (hIE : I * E = 0) (hIE' : I * E' = 0)
    {γ : ℝ} (hγ : γ < 1) (hS : ‖I + E - M‖ ≤ γ) (hS' : ‖I + E' - M‖ ≤ γ) :
    ∃ J₀ Binv : H →L[ℂ] H, E' * J₀ * E = J₀ ∧ IsSelfAdjoint Binv ∧ Binv * E = E * Binv ∧
      Binv * (star J₀ * J₀) = E ∧ J₀ * Binv * star J₀ = E' ∧
      ∀ R : H →L[ℂ] H, Commute R I → Commute R E → Commute R E' → Commute R M →
        Commute R J₀ ∧ Commute R (star J₀) ∧ Commute R Binv := by
  obtain ⟨J₀, Binv, hJ, hB, hBE, hBJ, hJB, _, hcomm⟩ :=
    exchange_explicit hI hE hE' hM hIE hIE' hγ hS hS'
  exact ⟨J₀, Binv, hJ, hB, hBE, hBJ, hJB, hcomm⟩

end RieszBases
