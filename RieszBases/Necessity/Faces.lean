module

public import RieszBases.Necessity.Elementary
public import RieszBases.Necessity.FaceGeometry
public import RieszBases.Necessity.Stationary
public import RieszBases.Toolkit.Exchange

@[expose] public section

/-!
# Opposite faces of a convex body with a Riesz basis have equal area

* `slice_le_of_exchange`: the analytic core. If two Borel sets `S₊, S₋ ⊆ 𝕋^{n+1}` have spectral
  projections at distance `≤ δ < 1` from `M̃`, and the spectral projections of
  `S₊ \ S₋` and `S₋ \ S₊` are carried by `{θ₀ = 0}` and `{θ₀ = ω}`, then the exchange lemma, the
  eigenfunction patching and the `J`-trace identity give
  `|{ξ : (0, ξ) ∈ S₊ \ S₋}| ≤ |{ξ : (ω, ξ) ∈ S₋ \ S₊}|`;
* `volume_sec_bot_le_top_of_normalized`: for a convex body `K ⊆ (-1/8, 1/8)^{n+1}` with a Riesz
  basis of exponentials with integer frequencies, the bottom face of `K` (in direction `x₀`) has at
  most the `n`-dimensional measure of the top face.
-/

open MeasureTheory Set Filter Topology Metric UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

namespace RieszBases

noncomputable local instance instMeasureSpaceUnitAddCircleFaces : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsProbabilityMeasureUnitAddCircleFaces :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

theorem norm_fourier_one (η : UnitAddCircle) : ‖fourier (T := (1 : ℝ)) 1 η‖ = 1 := by
  have h := norm_mFourier_apply (Fin.cons 1 0 : Fin (0 + 1) → ℤ)
    (Fin.cons η 0 : UnitAddTorus (Fin (0 + 1)))
  rwa [mFourier_cons_zero, Fin.cons_zero] at h


/-! ### Helpers: translations, the lift `𝕋 → (-1/2, 1/2]`, Fubini -/

section Helpers

theorem tendsto_add_nhdsGT (r c : ℝ) : Tendsto (fun a => a + c) (𝓝[>] r) (𝓝[>] (r + c)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun a ha => ?_⟩
  · exact ((continuous_id.add continuous_const : Continuous fun a : ℝ => a + c).tendsto r).mono_left nhdsWithin_le_nhds
  · simp only [mem_Ioi] at ha ⊢; linarith

theorem tendsto_add_nhdsLT (r c : ℝ) : Tendsto (fun a => a + c) (𝓝[<] r) (𝓝[<] (r + c)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun a ha => ?_⟩
  · exact ((continuous_id.add continuous_const : Continuous fun a : ℝ => a + c).tendsto r).mono_left nhdsWithin_le_nhds
  · simp only [mem_Iio] at ha ⊢; linarith

theorem eventually_nhdsGT_add_iff {P : ℝ → Prop} (r c : ℝ) :
    (∀ᶠ a in 𝓝[>] r, P (a + c)) ↔ ∀ᶠ b in 𝓝[>] (r + c), P b := by
  constructor
  · intro h
    have ht := tendsto_add_nhdsGT (r + c) (-c)
    rw [add_neg_cancel_right] at ht
    filter_upwards [ht.eventually h] with b hb
    simpa using hb
  · intro h
    exact (tendsto_add_nhdsGT r c).eventually h

theorem eventually_nhdsLT_add_iff {P : ℝ → Prop} (r c : ℝ) :
    (∀ᶠ a in 𝓝[<] r, P (a + c)) ↔ ∀ᶠ b in 𝓝[<] (r + c), P b := by
  constructor
  · intro h
    have ht := tendsto_add_nhdsLT (r + c) (-c)
    rw [add_neg_cancel_right] at ht
    filter_upwards [ht.eventually h] with b hb
    simpa using hb
  · intro h
    exact (tendsto_add_nhdsLT r c).eventually h

/-- The lift `𝕋 → (-1/2, 1/2]`. -/
noncomputable def liftC (η : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 (-1 / 2) η : ℝ)

theorem coe_liftC (η : UnitAddCircle) : ((liftC η : ℝ) : UnitAddCircle) = η :=
  AddCircle.coe_equivIoc

theorem liftC_coe {x : ℝ} (hx : x ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) :
    liftC (x : UnitAddCircle) = x := by
  have h' : x ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨hx.1, by linarith [hx.2]⟩
  exact AddCircle.equivIoc_coe_of_mem h'

theorem liftC_zero : liftC (0 : UnitAddCircle) = 0 := by
  have := liftC_coe (x := 0) ⟨by norm_num, by norm_num⟩
  simpa using this

theorem tLift_cons (η : UnitAddCircle) (ξ : UnitAddTorus (Fin n)) :
    tLift (n + 1) (Fin.cons η ξ) = consE (liftC η) (tLift n ξ) := by
  refine ext_consE ?_ ?_
  · rw [tLift_apply, consE_apply_zero]; rfl
  · ext i
    rw [tailE_apply, tLift_apply, tailE_consE, tLift_apply]
    rfl

theorem volume_tLift_preimage_add_le (z' : E^n) {F : Set (E^n)} (hF : MeasurableSet F) :
    volume {ξ : UnitAddTorus (Fin n) | z' + tLift n ξ ∈ F} ≤ volume F := by
  have hm : MeasurableSet ((fun p => z' + p) ⁻¹' F) := measurable_const_add z' hF
  have h1 : {ξ : UnitAddTorus (Fin n) | z' + tLift n ξ ∈ F} =
      tLift n ⁻¹' ((fun p => z' + p) ⁻¹' F) := rfl
  rw [h1, measurePreserving_tLift.measure_preimage hm.nullMeasurableSet,
    Measure.restrict_apply hm]
  calc volume ((fun p => z' + p) ⁻¹' F ∩ cCube n) ≤ volume ((fun p => z' + p) ⁻¹' F) :=
        measure_mono inter_subset_left
    _ = volume F := measure_preimage_add volume z' F

theorem volume_tLift_preimage_add_eq (z' : E^n) {F : Set (E^n)} (hF : MeasurableSet F)
    (hsub : (fun p => z' + p) ⁻¹' F ⊆ cCube n) :
    volume {ξ : UnitAddTorus (Fin n) | z' + tLift n ξ ∈ F} = volume F := by
  have hm : MeasurableSet ((fun p => z' + p) ⁻¹' F) := measurable_const_add z' hF
  have h1 : {ξ : UnitAddTorus (Fin n) | z' + tLift n ξ ∈ F} =
      tLift n ⁻¹' ((fun p => z' + p) ⁻¹' F) := rfl
  rw [h1, measurePreserving_tLift.measure_preimage hm.nullMeasurableSet,
    Measure.restrict_apply hm, inter_eq_left.2 hsub, measure_preimage_add]

/-- Fubini: a full-measure set of the torus contains, for some small `z'`, almost every point of
the line `a ↦ (a, z')`. -/
theorem exists_good_tail {P : UnitAddTorus (Fin (n + 1)) → Prop} (h : ∀ᵐ s, P s) :
    ∃ z' : E^n, ‖z'‖ < 1 / 8 ∧
      ∀ᵐ a : ℝ, consE a z' ∈ cCube (n + 1) → P (tProj (consE a z')) := by
  have h1 := ae_tProj_of_ae h
  have h2 := measurePreserving_consE.quasiMeasurePreserving.ae h1
  have h3 := (Measure.measurePreserving_swap (μ := (volume : Measure (E^n)))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h2
  have h4 := Measure.ae_ae_of_ae_prod h3
  have hne : volume (Metric.ball (0 : E^n) (1 / 8)) ≠ 0 :=
    (measure_ball_pos volume (0 : E^n) (by norm_num)).ne'
  have := ae_restrict_neBot.2 hne
  obtain ⟨z', hz'1, hz'2⟩ :=
    ((ae_restrict_of_ae (s := Metric.ball (0 : E^n) (1 / 8)) h4).and
      (ae_restrict_mem (μ := volume)
        (measurableSet_ball : MeasurableSet (Metric.ball (0 : E^n) (1 / 8))))).exists
  refine ⟨z', by simpa using hz'2, ?_⟩
  simpa using hz'1

theorem exists_mem_Ioo_of_ae {P : ℝ → Prop} (h : ∀ᵐ a, P a) {u v : ℝ} (huv : u < v) :
    ∃ a ∈ Ioo u v, P a := by
  have hne : volume (Ioo u v) ≠ 0 := by
    rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  have := ae_restrict_neBot.2 hne
  obtain ⟨a, ha1, ha2⟩ := ((ae_restrict_of_ae (s := Ioo u v) h).and
    (ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo u v)))).exists
  exact ⟨a, ha2, ha1⟩

end Helpers

section Core

variable {c : (Fin (n + 1) → ℤ) → ℂ} {γ : ℝ} (ν : Measure (Hull c γ))
  [IsProbabilityMeasure ν] (hν : ∀ k, MeasurePreserving (hullAct c γ k) ν ν)

/-- Vectors in the range of a spectral projection carried by `{θ₀ = η}` are eigenvectors of
`L_{e₀}` with eigenvalue `χ₁(η)`. -/
theorem twL_e0Z_of_spec {B : Set (UnitAddTorus (Fin (n + 1)))} (hB : MeasurableSet B)
    (η : UnitAddCircle) (h0 : (twRep ν hν).spec (B ∩ {θ | θ 0 = η}ᶜ) = 0) {x : TwH ν}
    (hx : (twRep ν hν).spec B x = x) : twL ν hν e0Z x = fourier 1 η • x := by
  have hm : MeasurableSet {θ : UnitAddTorus (Fin (n + 1)) | θ 0 = η} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hsplit : (twRep ν hν).spec B =
      (twRep ν hν).spec (B ∩ {θ | θ 0 = η}) + (twRep ν hν).spec (B ∩ {θ | θ 0 = η}ᶜ) := by
    rw [← (twRep ν hν).spec_union (hB.inter hm) (hB.inter hm.compl)
      (Set.disjoint_left.2 fun θ h1 h2 => h2.2 h1.2), ← Set.inter_union_distrib_left,
      Set.union_compl_self, Set.inter_univ]
  rw [h0, add_zero] at hsplit
  rw [hsplit] at hx
  exact (twRep ν hν).S_eq_smul_of_spec_eq (hB.inter hm) hx (norm_fourier_one η)
    fun θ hθ => by
      rw [show (e0Z : Fin (n + 1) → ℤ) = Fin.cons 1 0 from rfl, mFourier_cons_zero, hθ.2]

set_option maxHeartbeats 4000000 in
/-- **The analytic core of Theorem `thm:faces`.** -/
theorem slice_le_of_exchange {δ : ℝ} (hδ : δ < 1)
    {Sp Sm : Set (UnitAddTorus (Fin (n + 1)))} (hSp : MeasurableSet Sp) (hSm : MeasurableSet Sm)
    (hSpδ : ‖(twRep ν hν).spec Sp - twM ν‖ ≤ δ) (hSmδ : ‖(twRep ν hν).spec Sm - twM ν‖ ≤ δ)
    (ω : UnitAddCircle)
    (h0 : (twRep ν hν).spec ((Sp \ Sm) ∩ {θ | θ 0 = 0}ᶜ) = 0)
    (hω : (twRep ν hν).spec ((Sm \ Sp) ∩ {θ | θ 0 = ω}ᶜ) = 0) :
    (volume {ξ : UnitAddTorus (Fin n) |
        (Fin.cons 0 ξ : UnitAddTorus (Fin (n + 1))) ∈ Sp \ Sm}).toReal ≤
      (volume {ξ : UnitAddTorus (Fin n) |
        (Fin.cons ω ξ : UnitAddTorus (Fin (n + 1))) ∈ Sm \ Sp}).toReal := by
  set R := twRep ν hν with hR
  have happ : ∀ (A B : TwH ν →L[ℂ] TwH ν) (x : TwH ν), (A * B) x = A (B x) :=
    fun _ _ _ => rfl
  have hprod : ∀ {B C : Set (UnitAddTorus (Fin (n + 1)))}, MeasurableSet B → MeasurableSet C →
      R.spec B * R.spec C = R.spec (B ∩ C) := fun hB hC =>
    ContinuousLinearMap.ext fun y => R.spec_spec hB hC y
  have hI := R.isStarProjection_spec (hSp.inter hSm)
  have hE := R.isStarProjection_spec (hSp.diff hSm)
  have hE' := R.isStarProjection_spec (hSm.diff hSp)
  have hIE : R.spec (Sp ∩ Sm) * R.spec (Sp \ Sm) = 0 := by
    rw [hprod (hSp.inter hSm) (hSp.diff hSm),
      show Sp ∩ Sm ∩ (Sp \ Sm) = ∅ from Set.eq_empty_of_forall_notMem fun θ h => h.2.2 h.1.2,
      R.spec_empty]
  have hIE' : R.spec (Sp ∩ Sm) * R.spec (Sm \ Sp) = 0 := by
    rw [hprod (hSp.inter hSm) (hSm.diff hSp),
      show Sp ∩ Sm ∩ (Sm \ Sp) = ∅ from Set.eq_empty_of_forall_notMem fun θ h => h.2.2 h.1.1,
      R.spec_empty]
  have hSp_eq : R.spec Sp = R.spec (Sp ∩ Sm) + R.spec (Sp \ Sm) := by
    rw [← R.spec_union (hSp.inter hSm) (hSp.diff hSm)
      (Set.disjoint_left.2 fun θ h1 h2 => h2.2 h1.2), Set.inter_union_sdiff]
  have hSm_eq : R.spec Sm = R.spec (Sp ∩ Sm) + R.spec (Sm \ Sp) := by
    rw [← R.spec_union (hSp.inter hSm) (hSm.diff hSp)
      (Set.disjoint_left.2 fun θ h1 h2 => h2.2 h1.1), Set.inter_comm, Set.inter_union_sdiff]
  rw [hSp_eq] at hSpδ
  rw [hSm_eq] at hSmδ
  obtain ⟨J₀, Binv, hJ1, hBsa, hBE, hBJJ, hJBJ, hcomm⟩ :=
    exchange hI hE hE' (isStarProjection_twM ν) hIE hIE' hδ hSpδ hSmδ
  -- relations
  have hsa : ∀ {P : TwH ν →L[ℂ] TwH ν}, IsStarProjection P → star P = P :=
    fun h => h.isSelfAdjoint.star_eq
  have hEE : R.spec (Sp \ Sm) * R.spec (Sp \ Sm) = R.spec (Sp \ Sm) := hE.isIdempotentElem.eq
  have hE'E' : R.spec (Sm \ Sp) * R.spec (Sm \ Sp) = R.spec (Sm \ Sp) :=
    hE'.isIdempotentElem.eq
  have hJE : J₀ * R.spec (Sp \ Sm) = J₀ := by
    conv_lhs => rw [← hJ1]
    rw [mul_assoc, hEE, hJ1]
  have hE'J : R.spec (Sm \ Sp) * J₀ = J₀ := by
    conv_lhs => rw [← hJ1]
    rw [← mul_assoc, ← mul_assoc, hE'E', hJ1]
  have hEJs : R.spec (Sp \ Sm) * star J₀ = star J₀ := by
    have := congrArg star hJE
    rwa [star_mul, hsa hE] at this
  -- the ranges of `E` and `E'`
  have hran_E : ∀ x, R.spec (Sp \ Sm) x = x → x ∈ invSet ν hν := by
    intro x hx
    have := twL_e0Z_of_spec ν hν (hSp.diff hSm) 0 h0 hx
    rw [fourier_eval_zero, one_smul] at this
    exact this
  have hEs_inv : ∀ w, star J₀ w ∈ invSet ν hν := fun w =>
    hran_E _ (by rw [← happ, hEJs])
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, lam = fourier (T := (1 : ℝ)) 1 ω := ⟨_, rfl⟩
  have hlam1 : ‖lam‖ = 1 := by rw [hlam]; exact norm_fourier_one ω
  have hJ_eig : ∀ w, twL ν hν e0Z (J₀ w) = lam • J₀ w := fun w => by
    rw [hlam]
    exact twL_e0Z_of_spec ν hν (hSm.diff hSp) ω hω (by rw [← happ, hE'J])
  -- the eigenfunction
  obtain ⟨g, hg, hg1, hg01, hge, hsupp⟩ := exists_eigenpatch ν hν hlam1
  obtain ⟨Mg, hMg⟩ : ∃ T, T = twMul ν g hg hg1 := ⟨_, rfl⟩
  obtain ⟨Mgs, hMgs⟩ : ∃ T,
      T = twMul ν (star ∘ g) (measurable_star_comp hg) (norm_star_comp_le hg1) := ⟨_, rfl⟩
  have hMg_adj : ContinuousLinearMap.adjoint Mg = Mgs := by
    rw [hMg, hMgs]; exact adjoint_twMul ν g hg hg1
  have hMgs_adj : ContinuousLinearMap.adjoint Mgs = Mg := by
    rw [← hMg_adj, ContinuousLinearMap.adjoint_adjoint]
  have hMgMgs : ∀ w, Mg (Mgs (J₀ w)) = J₀ w := fun w => by
    rw [hMg, hMgs]; exact twMul_twMul_conj ν hν hg hg1 hg01 hsupp (hJ_eig w)
  have hMgs_inv : ∀ w, Mgs (J₀ w) ∈ invSet ν hν := fun w => by
    rw [hMgs]; exact twMul_conj_mem_invSet ν hν hg hg1 hlam1 hge (hJ_eig w)
  -- the operators `P` and `Q`
  obtain ⟨P, hP⟩ : ∃ T : TwH ν →L[ℂ] TwH ν, T = Binv * star J₀ * Mg := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ T : TwH ν →L[ℂ] TwH ν, T = Mgs * J₀ := ⟨_, rfl⟩
  have hcommR : ∀ (φ : Hull c γ → ℂ) (hφ : Measurable φ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1)
      (k : Fin n → ℤ), IsInvFn ν φ →
      Commute (twR ν φ hφ hφ1 k) P ∧ Commute (twR ν φ hφ hφ1 k) Q := by
    intro φ hφ hφ1 k hinv
    have hspec : ∀ {B : Set (UnitAddTorus (Fin (n + 1)))}, MeasurableSet B →
        Commute (twR ν φ hφ hφ1 k) (R.spec B) := fun hB =>
      R.spec_commute (fun j => twR_comm_twL ν hν hφ hφ1 hinv k j) hB
    obtain ⟨h1, h2, h3⟩ := hcomm (twR ν φ hφ hφ1 k) (hspec (hSp.inter hSm))
      (hspec (hSp.diff hSm)) (hspec (hSm.diff hSp)) (twR_comm_twM ν hφ hφ1 k)
    have hTMg : Commute (twR ν φ hφ hφ1 k) Mg := by
      rw [hMg]; exact twR_comm_twMul ν hφ hφ1 k hg hg1
    have hTMgs : Commute (twR ν φ hφ hφ1 k) Mgs := by
      rw [hMgs]; exact twR_comm_twMul ν hφ hφ1 k _ _
    rw [hP, hQ]
    exact ⟨(h3.mul_right h2).mul_right hTMg, hTMgs.mul_right h1⟩
  have hPadj : ContinuousLinearMap.adjoint P = Mgs * J₀ * Binv := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hP, star_mul, star_mul, star_star,
      ContinuousLinearMap.star_eq_adjoint Mg, hMg_adj, hBsa.star_eq, ← mul_assoc]
  have hQadj : ContinuousLinearMap.adjoint Q = star J₀ * Mg := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hQ, star_mul, ContinuousLinearMap.star_eq_adjoint Mgs,
      hMgs_adj]
  have hP1 : P (oneH ν) ∈ invSet ν hν := by
    apply hran_E
    rw [hP, happ, happ, ← happ (R.spec (Sp \ Sm)) Binv, ← hBE, happ, ← happ (R.spec (Sp \ Sm)),
      hEJs]
  have hP1' : ContinuousLinearMap.adjoint P (oneH ν) ∈ invSet ν hν := by
    rw [hPadj, happ, happ]; exact hMgs_inv _
  have hQ1 : Q (oneH ν) ∈ invSet ν hν := by
    rw [hQ, happ]; exact hMgs_inv _
  have hQ1' : ContinuousLinearMap.adjoint Q (oneH ν) ∈ invSet ν hν := by
    rw [hQadj, happ]; exact hEs_inv _
  have htr := jtrace ν hν (fun φ hφ hφ1 k hinv => ((hcommR φ hφ hφ1 k hinv).1).eq.symm)
    (fun φ hφ hφ1 k hinv => ((hcommR φ hφ hφ1 k hinv).2).eq.symm) hP1 hP1' hQ1 hQ1'
  have hPQ : P (Q (oneH ν)) = R.spec (Sp \ Sm) (oneH ν) := by
    rw [hP, hQ]
    simp only [happ]
    rw [hMgMgs, ← happ (star J₀), ← happ Binv, hBJJ]
  have hQP : Q (P (oneH ν)) = Mgs (R.spec (Sm \ Sp) (Mg (oneH ν))) := by
    rw [hP, hQ, ← hJBJ]
    simp only [happ]
  rw [hPQ, hQP, ← ContinuousLinearMap.adjoint_inner_left Mgs (R.spec (Sm \ Sp) (Mg (oneH ν)))
    (oneH ν), hMgs_adj] at htr
  -- evaluation of both sides
  have hGeig : koopOp ν hν e0Z (fnL2 ν g hg hg1) = fourier 1 ω • fnL2 ν g hg hg1 := by
    rw [← hlam]; exact koopOp_fnL2_eigen ν hν hg hg1 hge
  rw [R.inner_spec_self (hSp.diff hSm), R.inner_spec_self (hSm.diff hSp), hMg, twMul_oneH,
    spMeasure_oneH, spMeasure_eigen ν hν hGeig] at htr
  have htr' := Complex.ofReal_injective htr
  rw [measureReal_def, measureReal_def, boxMeasure_apply _ (hSp.diff hSm),
    boxMeasure_apply _ (hSm.diff hSp), lintegral_dirac, lintegral_smul_measure, lintegral_dirac,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul] at htr'
  rw [htr']
  have hgn : ‖fnL2 ν g hg hg1‖ ≤ 1 := norm_fnL2_le ν hg hg1
  have hc : ((‖fnL2 ν g hg hg1‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞).toReal ≤ 1 := by
    rw [ENNReal.coe_toReal, NNReal.coe_pow, coe_nnnorm]
    nlinarith [norm_nonneg (fnL2 ν g hg hg1)]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg hc

end Core

/-! ### The face inequality -/

set_option maxHeartbeats 4000000 in
/-- **Theorem `thm:faces`, inequality, normalized case.** For a convex body
`K ⊆ (-1/8, 1/8)^{n+1}` with a Riesz basis of exponentials with integer frequencies, the bottom face
has at most the `n`-dimensional measure of the top face. -/
theorem volume_sec_bot_le_top_of_normalized {K Λ₀ : Set (E^(n + 1))} (hK : IsConvexBody K)
    (hsmall : ∀ x ∈ K, ∀ i, |x i| < 1 / 8) (h : IsRieszBasisOfExponentials K Λ₀)
    (hZ : ∀ ξ ∈ Λ₀, ∀ j, ∃ m : ℤ, ξ j = m) :
    volume (sec K (botE K)) ≤ volume (sec K (topE K)) := by
  -- Step 0: the hull of the frequency set
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = interior K := ⟨_, rfl⟩
  have hΩK : Ω ⊆ K := hΩ ▸ interior_subset
  have hΩo : IsOpen Ω := hΩ ▸ isOpen_interior
  have hΩsmall : ∀ x ∈ Ω, ∀ i, |x i| < 1 / 4 := fun x hx i =>
    (hsmall x (hΩK hx) i).trans (by norm_num)
  have hΩcube : Ω ⊆ cCube (n + 1) := fun x hx i => by
    have := hsmall x (hΩK hx) i
    rw [abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hrestrict : volume.restrict K = volume.restrict Ω := by
    rw [hΩ]
    exact Measure.restrict_congr_set
      (interior_ae_eq_of_null_frontier (Convex.addHaar_frontier volume hK.2.1)).symm
  have hΩrb : IsRieszBasisOfExponentials Ω Λ₀ := by
    rw [isRieszBasisOfExponentials_iff] at h ⊢
    rwa [← hrestrict]
  obtain ⟨Kt, hKt⟩ : ∃ Kt, Kt = tLift (n + 1) ⁻¹' Ω := ⟨_, rfl⟩
  have hKtm : MeasurableSet Kt := hKt ▸ measurableEmbedding_tLift.measurable hΩm
  have hT := isRieszFamily_torus_of_isRieszBasis hΩcube hΩm hΩrb hZ
  rw [← hKt] at hT
  obtain ⟨γ, hγ0, hγ1, hFB⟩ := exists_formBound_of_isRieszFamily hKtm hT
  obtain ⟨ν, hνp, hν⟩ := exists_hullMeasure (fourierCoeffSet Kt) γ ⟨_, hFB⟩
  have := hνp
  -- Step 1: the fiber estimate for the twisted representation
  have hfib : ∀ᵐ s, ‖(twRep ν hν).spec {θ | s + θ ∈ Kt} - twM ν‖ ≤ γ :=
    ae_norm_spec_sub_le (twRep ν hν) hKtm (isStarProjection_twM ν).isSelfAdjoint hγ0
      (fun S φ x => test_twRep ν hν (hull_test ν hν) S φ x)
  -- Step 2: the point `z'` and the good heights
  obtain ⟨z', hz'b, hz'ae⟩ := exists_good_tail hfib
  have hz'i : ∀ i, |z' i| < 1 / 8 := fun i => (abs_coord_le_norm z' i).trans_lt hz'b
  have hcoord : ∀ a : ℝ, |a| < 1 / 4 → ∀ i, |(consE a z') i| < 1 / 4 := by
    intro a ha i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · rw [consE_apply_succ]; exact (hz'i j).trans (by norm_num)
  have hgood : ∀ᵐ a : ℝ, |a| < 1 / 4 →
      ‖(twRep ν hν).spec {θ | consE a z' + tLift (n + 1) θ ∈ Ω} - twM ν‖ ≤ γ := by
    filter_upwards [hz'ae] with a ha hlt
    have hset : {θ | tProj (consE a z') + θ ∈ Kt} =
        {θ : UnitAddTorus (Fin (n + 1)) | consE a z' + tLift (n + 1) θ ∈ Ω} := by
      rw [hKt]; exact (setOf_add_tLift_mem_eq hΩsmall (hcoord a hlt)).symm
    rw [← hset]
    refine ha fun i => ?_
    have := hcoord a hlt i
    rw [abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  -- Step 3: the heights `r₀ < r₁` and the sequences `a_j^± → r₀`
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = botE K := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r, r = topE K := ⟨_, rfl⟩
  have hr₀b : |r₀| < 1 / 8 := by
    obtain ⟨x, hx, hx0⟩ := hK.exists_botE
    rw [hr₀, ← hx0]; exact hsmall x hx 0
  have hr₁b : |r₁| < 1 / 8 := by
    obtain ⟨x, hx, hx0⟩ := hK.exists_topE
    rw [hr₁, ← hx0]; exact hsmall x hx 0
  have hr₀₁ : r₀ < r₁ := by rw [hr₀, hr₁]; exact hK.botE_lt_topE
  have hδpos : ∀ j : ℕ, 0 < 1 / 8 * (1 / ((j : ℝ) + 1)) := fun j => by positivity
  have hδle : ∀ j : ℕ, 1 / 8 * (1 / ((j : ℝ) + 1)) ≤ 1 / 8 := fun j => by
    have : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    nlinarith
  have hexp : ∀ j : ℕ, ∃ a ∈ Ioo r₀ (r₀ + 1 / 8 * (1 / ((j : ℝ) + 1))),
      ‖(twRep ν hν).spec {θ | consE a z' + tLift (n + 1) θ ∈ Ω} - twM ν‖ ≤ γ := by
    intro j
    obtain ⟨a, ha, haγ⟩ := exists_mem_Ioo_of_ae hgood
      (show r₀ < r₀ + 1 / 8 * (1 / ((j : ℝ) + 1)) by linarith [hδpos j])
    refine ⟨a, ha, haγ ?_⟩
    have := hδle j
    rw [abs_lt] at hr₀b ⊢
    constructor <;> linarith [ha.1, ha.2]
  have hexm : ∀ j : ℕ, ∃ a ∈ Ioo (r₀ - 1 / 8 * (1 / ((j : ℝ) + 1))) r₀,
      ‖(twRep ν hν).spec {θ | consE a z' + tLift (n + 1) θ ∈ Ω} - twM ν‖ ≤ γ := by
    intro j
    obtain ⟨a, ha, haγ⟩ := exists_mem_Ioo_of_ae hgood
      (show r₀ - 1 / 8 * (1 / ((j : ℝ) + 1)) < r₀ by linarith [hδpos j])
    refine ⟨a, ha, haγ ?_⟩
    have := hδle j
    rw [abs_lt] at hr₀b ⊢
    constructor <;> linarith [ha.1, ha.2]
  choose ap hap hapγ using hexp
  choose am ham hamγ using hexm
  have hδt : Tendsto (fun j : ℕ => 1 / 8 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 8 : ℝ)
  have hap_t : Tendsto ap atTop (𝓝[>] r₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => (hap j).1⟩
    have hup : Tendsto (fun j : ℕ => r₀ + 1 / 8 * (1 / ((j : ℝ) + 1))) atTop (𝓝 r₀) := by
      simpa using (tendsto_const_nhds (x := r₀)).add hδt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun j => (hap j).1.le) (fun j => (hap j).2.le)
  have ham_t : Tendsto am atTop (𝓝[<] r₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => (ham j).2⟩
    have hlo : Tendsto (fun j : ℕ => r₀ - 1 / 8 * (1 / ((j : ℝ) + 1))) atTop (𝓝 r₀) := by
      simpa using (tendsto_const_nhds (x := r₀)).sub hδt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun j => (ham j).1.le) (fun j => (ham j).2.le)
  -- Step 4: the one-sided limit sets
  obtain ⟨Sp, hSpdef⟩ : ∃ S : Set (UnitAddTorus (Fin (n + 1))),
      S = {θ | ∀ᶠ a in 𝓝[>] r₀, consE a z' + tLift (n + 1) θ ∈ Ω} := ⟨_, rfl⟩
  obtain ⟨Sm, hSmdef⟩ : ∃ S : Set (UnitAddTorus (Fin (n + 1))),
      S = {θ | ∀ᶠ a in 𝓝[<] r₀, consE a z' + tLift (n + 1) θ ∈ Ω} := ⟨_, rfl⟩
  have hΩcv : Convex ℝ Ω := hΩ ▸ hK.2.1.interior
  have hconv : ∀ θ : UnitAddTorus (Fin (n + 1)),
      Convex ℝ {a : ℝ | consE a z' + tLift (n + 1) θ ∈ Ω} := fun θ =>
    convex_setOf_consE_add_mem hΩcv z' _
  have hPam : ∀ a : ℝ, MeasurableSet
      {θ : UnitAddTorus (Fin (n + 1)) | consE a z' + tLift (n + 1) θ ∈ Ω} := fun a =>
    (measurable_const.add measurableEmbedding_tLift.measurable) hΩm
  have hlimp : ∀ θ, ∀ᶠ j in atTop,
      (θ ∈ {θ : UnitAddTorus (Fin (n + 1)) | consE (ap j) z' + tLift (n + 1) θ ∈ Ω} ↔
        θ ∈ Sp) := by
    intro θ
    rw [hSpdef]
    exact eventually_iff_of_tendsto (convex_eventually_or_gt (hconv θ) r₀) hap_t
  have hlimm : ∀ θ, ∀ᶠ j in atTop,
      (θ ∈ {θ : UnitAddTorus (Fin (n + 1)) | consE (am j) z' + tLift (n + 1) θ ∈ Ω} ↔
        θ ∈ Sm) := by
    intro θ
    rw [hSmdef]
    exact eventually_iff_of_tendsto (convex_eventually_or_lt (hconv θ) r₀) ham_t
  have hSpm : MeasurableSet Sp := by
    have e : Sp = {θ | ∀ᶠ j in atTop,
        θ ∈ {θ : UnitAddTorus (Fin (n + 1)) | consE (ap j) z' + tLift (n + 1) θ ∈ Ω}} := by
      ext θ
      constructor
      · intro hθ
        filter_upwards [hlimp θ] with j hj
        exact hj.2 hθ
      · intro hθ
        obtain ⟨j, hj1, hj2⟩ := (hθ.and (hlimp θ)).exists
        exact hj2.1 hj1
    rw [e]
    exact measurableSet_eventually fun j => hPam (ap j)
  have hSmm : MeasurableSet Sm := by
    have e : Sm = {θ | ∀ᶠ j in atTop,
        θ ∈ {θ : UnitAddTorus (Fin (n + 1)) | consE (am j) z' + tLift (n + 1) θ ∈ Ω}} := by
      ext θ
      constructor
      · intro hθ
        filter_upwards [hlimm θ] with j hj
        exact hj.2 hθ
      · intro hθ
        obtain ⟨j, hj1, hj2⟩ := (hθ.and (hlimm θ)).exists
        exact hj2.1 hj1
    rw [e]
    exact measurableSet_eventually fun j => hPam (am j)
  -- Step 5: the estimate passes to the limits
  have hSpγ : ‖(twRep ν hν).spec Sp - twM ν‖ ≤ γ :=
    norm_sub_le_of_tendsto (T := fun j => (twRep ν hν).spec
        {θ | consE (ap j) z' + tLift (n + 1) θ ∈ Ω}) (S := fun _ => twM ν) hγ0
      (fun y => (twRep ν hν).tendsto_spec (fun j => hPam (ap j)) hSpm hlimp y)
      (fun y => tendsto_const_nhds) hapγ
  have hSmγ : ‖(twRep ν hν).spec Sm - twM ν‖ ≤ γ :=
    norm_sub_le_of_tendsto (T := fun j => (twRep ν hν).spec
        {θ | consE (am j) z' + tLift (n + 1) θ ∈ Ω}) (S := fun _ => twM ν) hγ0
      (fun y => (twRep ν hν).tendsto_spec (fun j => hPam (am j)) hSmm hlimm y)
      (fun y => tendsto_const_nhds) hamγ
  -- Step 6: slices of `S₊` and `S₋`
  have hpt : ∀ (a : ℝ) (η : UnitAddCircle) (ξ : UnitAddTorus (Fin n)),
      consE a z' + tLift (n + 1) (Fin.cons η ξ) = consE (a + liftC η) (z' + tLift n ξ) := by
    intro a η ξ
    rw [tLift_cons, ← consE_add]
  have hSp_cons : ∀ (η : UnitAddCircle) (ξ : UnitAddTorus (Fin n)),
      (Fin.cons η ξ : UnitAddTorus (Fin (n + 1))) ∈ Sp ↔
        ∀ᶠ b in 𝓝[>] (r₀ + liftC η), consE b (z' + tLift n ξ) ∈ Ω := by
    intro η ξ
    rw [hSpdef, mem_ofPred_eq]
    simp_rw [hpt]
    exact eventually_nhdsGT_add_iff (P := fun b => consE b (z' + tLift n ξ) ∈ Ω) r₀ (liftC η)
  have hSm_cons : ∀ (η : UnitAddCircle) (ξ : UnitAddTorus (Fin n)),
      (Fin.cons η ξ : UnitAddTorus (Fin (n + 1))) ∈ Sm ↔
        ∀ᶠ b in 𝓝[<] (r₀ + liftC η), consE b (z' + tLift n ξ) ∈ Ω := by
    intro η ξ
    rw [hSmdef, mem_ofPred_eq]
    simp_rw [hpt]
    exact eventually_nhdsLT_add_iff (P := fun b => consE b (z' + tLift n ξ) ∈ Ω) r₀ (liftC η)
  have hconvp : ∀ p : E^n, Convex ℝ {b : ℝ | consE b p ∈ Ω} := fun p => by
    have := convex_setOf_consE_add_mem hΩcv p 0
    simpa using this
  have hmeas0 : ∀ η : UnitAddCircle,
      MeasurableSet {θ : UnitAddTorus (Fin (n + 1)) | θ 0 = η} := fun η =>
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  -- the bottom: `S₊ \ S₋` is carried by `θ₀ = 0`
  have hnull0 : (twRep ν hν).spec ((Sp \ Sm) ∩ {θ | θ 0 = 0}ᶜ) = 0 := by
    refine spec_eq_zero_of_null_slices ν hν ((hSpm.diff hSmm).inter (hmeas0 0).compl)
      fun η => ?_
    by_cases hη : η = 0
    · refine measure_mono_null (fun ξ hξ => ?_) measure_empty
      exact hξ.2 (by simp [hη])
    · refine measure_mono_null (t := {ξ : UnitAddTorus (Fin n) |
          z' + tLift n ξ ∈ frontier (lowerTail K (r₀ + liftC η))}) (fun ξ hξ => ?_)
        (le_antisymm ((volume_tLift_preimage_add_le z' isClosed_frontier.measurableSet).trans
          (volume_frontier_lowerTail hK.2.1 _).le) bot_le)
      obtain ⟨⟨hp, hm⟩, -⟩ := hξ
      rw [hSp_cons] at hp
      rw [hSm_cons] at hm
      have hm' := (convex_eventually_or_lt (hconvp (z' + tLift n ξ)) (r₀ + liftC η)).resolve_left hm
      rw [hΩ] at hp hm'
      obtain ⟨hmemK, hlt⟩ := mem_and_forall_lt_notMem hK hp hm'
      have hb : botE K ≤ r₀ + liftC η := by simpa using hK.botE_le hmemK
      have hh : botE K < r₀ + liftC η := by
        refine lt_of_le_of_ne hb fun heq => hη ?_
        have h0 : liftC η = 0 := by linarith
        rw [← coe_liftC η, h0]
        rfl
      exact mem_frontier_lowerTail hK hh hmemK hlt
  -- the top: `S₋ \ S₊` is carried by `θ₀ = ω`
  obtain ⟨ω, hω⟩ : ∃ ω : UnitAddCircle, ω = ((r₁ - r₀ : ℝ) : UnitAddCircle) := ⟨_, rfl⟩
  have hliftω : liftC ω = r₁ - r₀ := by
    rw [hω]
    refine liftC_coe ⟨?_, ?_⟩
    · rw [abs_lt] at hr₀b hr₁b; linarith
    · rw [abs_lt] at hr₀b hr₁b; linarith
  have hnullω : (twRep ν hν).spec ((Sm \ Sp) ∩ {θ | θ 0 = ω}ᶜ) = 0 := by
    refine spec_eq_zero_of_null_slices ν hν ((hSmm.diff hSpm).inter (hmeas0 ω).compl)
      fun η => ?_
    by_cases hη : η = ω
    · refine measure_mono_null (fun ξ hξ => ?_) measure_empty
      exact hξ.2 (by simp [hη])
    · refine measure_mono_null (t := {ξ : UnitAddTorus (Fin n) |
          z' + tLift n ξ ∈ frontier (upperTail K (r₀ + liftC η))}) (fun ξ hξ => ?_)
        (le_antisymm ((volume_tLift_preimage_add_le z' isClosed_frontier.measurableSet).trans
          (volume_frontier_upperTail hK.2.1 _).le) bot_le)
      obtain ⟨⟨hm, hp⟩, -⟩ := hξ
      rw [hSp_cons] at hp
      rw [hSm_cons] at hm
      have hp' := (convex_eventually_or_gt (hconvp (z' + tLift n ξ)) (r₀ + liftC η)).resolve_left hp
      rw [hΩ] at hm hp'
      obtain ⟨hmemK, hgt⟩ := mem_and_forall_gt_notMem hK hm hp'
      have hb : r₀ + liftC η ≤ topE K := by simpa using hK.le_topE hmemK
      have hh : r₀ + liftC η < topE K := by
        refine lt_of_le_of_ne hb fun heq => hη ?_
        have h0 : liftC η = r₁ - r₀ := by linarith
        rw [← coe_liftC η, h0, hω]
      exact mem_frontier_upperTail hK hh hmemK hgt
  -- Step 7: the analytic core
  have hcore := slice_le_of_exchange ν hν hγ1 hSpm hSmm hSpγ hSmγ ω hnull0 hnullω
  -- Step 8: evaluation of the slices
  have hDm : MeasurableSet (interior (sec K r₀)) := isOpen_interior.measurableSet
  have hsub0 : (fun p => z' + p) ⁻¹' interior (sec K r₀) ⊆ cCube n := by
    intro p hp i
    have hp0 : z' + p ∈ sec K r₀ := interior_subset hp
    have hp' : consE r₀ (z' + p) ∈ K := hp0
    have h1 := hsmall _ hp' i.succ
    rw [consE_apply_succ, PiLp.add_apply] at h1
    have h2 := hz'i i
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hslice0 : {ξ : UnitAddTorus (Fin n) | z' + tLift n ξ ∈ interior (sec K r₀)} ⊆
      {ξ : UnitAddTorus (Fin n) | (Fin.cons 0 ξ : UnitAddTorus (Fin (n + 1))) ∈ Sp \ Sm} := by
    intro ξ hξ
    refine ⟨?_, ?_⟩
    · rw [hSp_cons, liftC_zero, add_zero, hΩ]
      have := eventually_consE_mem_interior hK (hr₀ ▸ hξ)
      rwa [← hr₀] at this
    · rw [hSm_cons, liftC_zero, add_zero]
      intro hev
      obtain ⟨b, hb1, hb2⟩ := (hev.and (self_mem_nhdsWithin : Iio r₀ ∈ 𝓝[<] r₀)).exists
      have := hK.botE_le (hΩK hb1)
      rw [consE_apply_zero, ← hr₀] at this
      exact absurd hb2 (not_lt.2 this)
  have hsliceω : {ξ : UnitAddTorus (Fin n) | (Fin.cons ω ξ : UnitAddTorus (Fin (n + 1))) ∈ Sm \ Sp}
      ⊆ {ξ : UnitAddTorus (Fin n) | z' + tLift n ξ ∈ sec K r₁} := by
    intro ξ hξ
    have hm := hξ.1
    rw [hSm_cons, hliftω, add_sub_cancel] at hm
    show consE r₁ (z' + tLift n ξ) ∈ K
    exact hK.1.isClosed.mem_of_tendsto
      (((continuous_consE_left _).tendsto r₁).mono_left (nhdsWithin_le_nhds (s := Iio r₁)))
      (hm.mono fun b hb => hΩK hb)
  have hvol0 : volume (sec K r₀) ≤
      volume {ξ : UnitAddTorus (Fin n) | (Fin.cons 0 ξ : UnitAddTorus (Fin (n + 1))) ∈ Sp \ Sm} := by
    calc volume (sec K r₀) = volume (interior (sec K r₀)) :=
          (measure_congr (interior_ae_eq_of_null_frontier
            (Convex.addHaar_frontier volume (hK.sec_convex r₀)))).symm
      _ = volume {ξ : UnitAddTorus (Fin n) | z' + tLift n ξ ∈ interior (sec K r₀)} :=
          (volume_tLift_preimage_add_eq z' hDm hsub0).symm
      _ ≤ _ := measure_mono hslice0
  have hvolω : volume {ξ : UnitAddTorus (Fin n) |
      (Fin.cons ω ξ : UnitAddTorus (Fin (n + 1))) ∈ Sm \ Sp} ≤ volume (sec K r₁) :=
    (measure_mono hsliceω).trans
      (volume_tLift_preimage_add_le z' (hK.sec_isCompact r₁).isClosed.measurableSet)
  have hfin0 : volume (sec K r₀) ≠ ⊤ := (hK.sec_isCompact r₀).measure_lt_top.ne
  have hfin1 : volume (sec K r₁) ≠ ⊤ := (hK.sec_isCompact r₁).measure_lt_top.ne
  rw [← hr₀, ← hr₁, ← ENNReal.toReal_le_toReal hfin0 hfin1]
  calc (volume (sec K r₀)).toReal
      ≤ (volume {ξ : UnitAddTorus (Fin n) |
          (Fin.cons 0 ξ : UnitAddTorus (Fin (n + 1))) ∈ Sp \ Sm}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) hvol0
    _ ≤ (volume {ξ : UnitAddTorus (Fin n) |
          (Fin.cons ω ξ : UnitAddTorus (Fin (n + 1))) ∈ Sm \ Sp}).toReal := hcore
    _ ≤ (volume (sec K r₁)).toReal := ENNReal.toReal_mono hfin1 hvolω

end RieszBases
