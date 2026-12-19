module

public import RieszBases.Planar.DLStep
public import RieszBases.Planar.Peel
public import RieszBases.Convex

@[expose] public section

/-!
# Centrally symmetric polygons admit Riesz bases of exponentials

* `good_add_segment`: if `Z'` is compact, convex and good, and `Z' + [-u/2, u/2]` has nonempty
  interior, then `Z' + [-u/2, u/2]` is good (an affine change of variables reduces this to
  `good_normalized`);
* `good_convexHull_of_symm`: induction on the number of vertices, using `exists_peel`;
* `sufficiency_dim_two`: every centrally symmetric convex polygon with nonempty interior admits a
  Riesz basis of exponentials.
-/

open MeasureTheory Set Finset
open scoped Pointwise

namespace RieszBases

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### The linear map `x ↦ x₀ v + x₁ u` -/

/-- The linear isomorphism `x ↦ x₀ v + x₁ u` for linearly independent `v, u`. -/
noncomputable def basisCLE (v u : E2) (hD : v 0 * u 1 - v 1 * u 0 ≠ 0) : E2 ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => x 0 • v + x 1 • u
      invFun := fun y => (v 0 * u 1 - v 1 * u 0)⁻¹ •
        pt (y 0 * u 1 - y 1 * u 0) (v 0 * y 1 - v 1 * y 0)
      map_add' := by
        intro x y
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := by
        intro r x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      left_inv := by
        intro x
        apply ext2 <;> simp <;> field_simp <;> ring
      right_inv := by
        intro y
        apply ext2 <;> simp <;> field_simp <;> ring }

theorem basisCLE_apply (v u : E2) (hD : v 0 * u 1 - v 1 * u 0 ≠ 0) (x : E2) :
    basisCLE v u hD x = x 0 • v + x 1 • u :=
  rfl

/-! ### Lemma `lem:dlgeneral` -/

theorem image_add_convexHull (c : E2) (s : Set E2) :
    (fun x => x + c) '' convexHull ℝ s = convexHull ℝ ((fun x => x + c) '' s) := by
  have h := (AffineEquiv.constVAdd ℝ E2 c).toAffineMap.image_convexHull s
  have hf : ⇑(AffineEquiv.constVAdd ℝ E2 c).toAffineMap = fun x => x + c := by
    funext x
    simp [add_comm]
  rw [hf] at h
  exact h

/-- **The Debernardi–Lev step** (Lemma `lem:dlgeneral`). -/
theorem good_add_segment {Z' : Set E2} (hc : IsCompact Z') (hcv : Convex ℝ Z')
    (hne : Z'.Nonempty) {u : E2} (hu : u ≠ 0)
    (hint : (interior (Z' + segment ℝ (-((1 / 2 : ℝ) • u)) ((1 / 2 : ℝ) • u))).Nonempty)
    (hgood : Good Z') : Good (Z' + segment ℝ (-((1 / 2 : ℝ) • u)) ((1 / 2 : ℝ) • u)) := by
  set Z := Z' + segment ℝ (-((1 / 2 : ℝ) • u)) ((1 / 2 : ℝ) • u) with hZ
  set ℓ : E2 → ℝ := lf (-u 1) (u 0) with hℓ
  have hℓu : ℓ u = 0 := by simp only [hℓ, lf]; ring
  have hℓcont : Continuous ℓ := by rw [hℓ]; unfold lf; fun_prop
  obtain ⟨p, hp, hpmin⟩ := hc.exists_isMinOn hne hℓcont.continuousOn
  obtain ⟨q, hq, hqmax⟩ := hc.exists_isMaxOn hne hℓcont.continuousOn
  have hpmin' : ∀ w ∈ Z', ℓ p ≤ ℓ w := fun w hw => isMinOn_iff.1 hpmin w hw
  have hqmax' : ∀ w ∈ Z', ℓ w ≤ ℓ q := fun w hw => isMaxOn_iff.1 hqmax w hw
  -- `ℓ` is not constant on `Z'`
  have hpq : ℓ p < ℓ q := by
    by_contra hle
    push Not at hle
    have hconst : ∀ z ∈ Z, ℓ z = ℓ p := by
      intro z hz
      rw [hZ, Set.mem_add] at hz
      obtain ⟨w, hw, s, hs, rfl⟩ := hz
      obtain ⟨t, -, rfl⟩ := (mem_segment_half_iff u s).1 hs
      rw [hℓ, lf_add, lf_smul, ← hℓ, hℓu, mul_zero, add_zero]
      exact le_antisymm ((hqmax' w hw).trans hle) (hpmin' w hw)
    obtain ⟨z, hz⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    set n : E2 := pt (-u 1) (u 0) with hn
    have hℓn : 0 < ℓ n := by
      have : ℓ n = u 1 ^ 2 + u 0 ^ 2 := by simp only [hℓ, hn, lf, pt_apply_zero, pt_apply_one]; ring
      rw [this]
      rcases ne_zero_coord hu with h | h
      · have := lt_of_le_of_ne (sq_nonneg (u 0)) (Ne.symm (pow_ne_zero 2 h))
        nlinarith [sq_nonneg (u 1)]
      · have := lt_of_le_of_ne (sq_nonneg (u 1)) (Ne.symm (pow_ne_zero 2 h))
        nlinarith [sq_nonneg (u 0)]
    set ε : ℝ := r / (2 * (‖n‖ + 1)) with hε
    have hε0 : 0 < ε := by positivity
    have hmem : z + ε • n ∈ Z := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε0.le, hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg n]
    have h1 := hconst _ hmem
    have h2 := hconst z (interior_subset hz)
    rw [hℓ, lf_add, lf_smul, ← hℓ, h2] at h1
    nlinarith
  -- the affine map `T x = x₀ (q - p) + x₁ u + p - u/2`
  set v := q - p with hv
  have hℓv : ℓ v = ℓ q - ℓ p := by rw [hv, hℓ, lf_sub]
  have hD : v 0 * u 1 - v 1 * u 0 ≠ 0 := by
    have : ℓ v = -(v 0 * u 1 - v 1 * u 0) := by simp only [hℓ, lf]; ring
    intro h0
    rw [h0, neg_zero] at this
    linarith
  set A := basisCLE v u hD with hA
  set b : E2 := p - (1 / 2 : ℝ) • u with hb
  set T : E2 → E2 := fun x => A x + b with hT
  have hTe2 : ∀ (x : E2) (t : ℝ), T (x + t • e2) = T x + t • u := by
    intro x t
    simp only [hT, hA, basisCLE_apply, add_smul_e2_apply_zero, add_smul_e2_apply_one, add_smul]
    abel
  have hTpt : ∀ s : ℝ, T (pt s (1 / 2)) = p + s • (q - p) := by
    intro s
    simp only [hT, hA, basisCLE_apply, pt_apply_zero, pt_apply_one, hb, hv]
    module
  have hℓT : ∀ x, ℓ (T x) = ℓ p + x 0 * (ℓ q - ℓ p) := by
    intro x
    simp only [hT, hA, basisCLE_apply, hb]
    rw [hℓ, lf_add, lf_add, lf_sub, lf_smul, lf_smul, lf_smul, ← hℓ, hℓu, hℓv]
    ring
  set Z'' := T ⁻¹' Z' with hZ''
  have hTh : ⇑((A : E2 ≃L[ℝ] E2).toHomeomorph.trans (Homeomorph.addRight b)) = T := rfl
  have hZ''c : IsCompact Z'' := by
    rw [hZ'', ← hTh]
    exact (Homeomorph.isCompact_preimage _).2 hc
  have hZ''cv : Convex ℝ Z'' := by
    intro x hx y hy a' b' ha hb' hab
    show T (a' • x + b' • y) ∈ Z'
    have : T (a' • x + b' • y) = a' • T x + b' • T y := by
      simp only [hT, map_add, map_smul]
      have hbb : b = (a' + b') • b := by rw [hab, one_smul]
      conv_lhs => rw [hbb]
      module
    rw [this]
    exact hcv hx hy ha hb' hab
  have hN1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → pt s (1 / 2) ∈ Z'' := by
    intro s h0 h1
    show T (pt s (1 / 2)) ∈ Z'
    rw [hTpt]
    exact hcv.add_smul_sub_mem hp hq ⟨h0, h1⟩
  have hN2 : ∀ z ∈ Z'', 0 ≤ z 0 ∧ z 0 ≤ 1 := by
    intro z hz
    have h1 := hpmin' _ hz
    have h2 := hqmax' _ hz
    rw [hℓT] at h1 h2
    have hd : 0 < ℓ q - ℓ p := by linarith
    constructor
    · nlinarith
    · nlinarith
  have hpre : T ⁻¹' Z = thicken Z'' := by
    ext z
    simp only [Set.mem_preimage, hZ, Set.mem_add, thicken, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, s, hs, hws⟩
      obtain ⟨t, ht, rfl⟩ := (mem_segment_half_iff u s).1 hs
      refine ⟨z - t • e2, ?_, t, ht, by abel⟩
      show T (z - t • e2) ∈ Z'
      have h1 := hTe2 (z - t • e2) t
      rw [sub_add_cancel] at h1
      have : T (z - t • e2) = w := by
        rw [← hws] at h1
        exact add_right_cancel h1.symm
      rw [this]
      exact hw
    · rintro ⟨w, hw, t, ht, rfl⟩
      exact ⟨T w, hw, t • u, (mem_segment_half_iff u _).2 ⟨t, ht, rfl⟩, (hTe2 w t).symm⟩
  have hgood'' : Good Z'' := hgood.preimage_affine A b
  have hgood3 : Good (thicken Z'') := good_normalized hZ''c hZ''cv hN1 hN2 hgood''
  rw [← hpre] at hgood3
  have himg := hgood3.image_affine A b
  have hsurj : Function.Surjective T := fun y => ⟨A.symm (y - b), by simp [hT]⟩
  rwa [Set.image_preimage_eq _ hsurj] at himg

/-! ### Induction on the number of vertices -/

/-- **Induction on the number of vertices** (proof of Theorem `thm:dimtwo`). -/
theorem good_convexHull_of_symm : ∀ (n : ℕ) (V : Finset E2), V.card ≤ n →
    (∀ v ∈ V, -v ∈ V) → (∀ v ∈ V, v ∈ (convexHull ℝ (V : Set E2)).extremePoints ℝ) →
      Good (convexHull ℝ (V : Set E2)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro V hV _ _
    have : V = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hV)
    subst this
    simp only [Finset.coe_empty, convexHull_empty]
    exact good_of_volume_eq_zero measure_empty
  | succ n ih =>
    intro V hV hsym hext
    by_cases hint : (interior (convexHull ℝ (V : Set E2))).Nonempty
    · obtain ⟨u, V', hu, hcard, hsym', hP⟩ := exists_peel V hsym hext hint
      set P' := convexHull ℝ (V' : Set E2) with hP'
      set W := V'.filter (fun v => v ∈ P'.extremePoints ℝ) with hW
      have hWset : (W : Set E2) = P'.extremePoints ℝ := by
        ext v
        simp only [hW, Finset.coe_filter, Set.mem_ofPred_eq]
        exact ⟨fun h => h.2, fun h => ⟨extremePoints_convexHull_subset h, h⟩⟩
      have hWhull : convexHull ℝ (W : Set E2) = P' := by
        rw [hWset]; exact convexHull_extremePoints_finset V'
      have hP'sym := convexHull_symm hsym'
      have hWsym : ∀ v ∈ W, -v ∈ W := by
        intro v hv
        have hv' : v ∈ P'.extremePoints ℝ := by rw [← hWset]; exact hv
        rw [← Finset.mem_coe, hWset]
        exact neg_mem_extremePoints hP'sym hv'
      have hWext : ∀ v ∈ W, v ∈ (convexHull ℝ (W : Set E2)).extremePoints ℝ := by
        rw [hWhull]
        intro v hv
        rw [← hWset]
        exact hv
      have hWcard : W.card ≤ n := (Finset.card_filter_le _ _).trans (by omega)
      have hgood' := ih W hWcard hWsym hWext
      rw [hWhull] at hgood'
      rw [hP] at hint ⊢
      have hne : P'.Nonempty := by
        obtain ⟨z, hz⟩ := hint
        obtain ⟨w, hw, -⟩ := Set.mem_add.1 (interior_subset hz)
        exact ⟨w, hw⟩
      exact good_add_segment (V'.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
        (convex_convexHull ℝ _) hne hu hint hgood'
    · apply good_of_volume_eq_zero
      by_contra hpos
      exact hint (interior_nonempty_of_volume_pos (convex_convexHull ℝ _)
        (pos_iff_ne_zero.2 hpos))

/-! ### Theorem `thm:dimtwo` -/

/-- **`sufficiency_dim_two`** (Theorem `thm:dimtwo`; [DL22, Theorem 1.1] for `d = 2`). Every
centrally symmetric convex polygon with nonempty interior admits a Riesz basis of exponentials. -/
theorem sufficiency_dim_two (P : Set (EuclideanSpace ℝ (Fin 2))) (hP : IsPolytope P)
    (hint : (interior P).Nonempty) (hsym : IsCentrallySymmetric P) :
    AdmitsRieszBasisOfExponentials P := by
  classical
  obtain ⟨V₀, rfl⟩ := hP
  obtain ⟨c, hc⟩ := hsym
  set V₁ := V₀.image (fun v => v - c) with hV₁
  have himg : (fun x => x + c) '' convexHull ℝ (V₁ : Set E2) = convexHull ℝ (V₀ : Set E2) := by
    rw [image_add_convexHull]
    congr 1
    ext x
    simp only [hV₁, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      simpa using hw
    · intro hx
      exact ⟨x - c, ⟨x, hx, rfl⟩, by abel⟩
  set P₁ := convexHull ℝ (V₁ : Set E2) with hP₁
  have hP₁sym : ∀ z ∈ P₁, -z ∈ P₁ := by
    intro z hz
    have h1 : z + c ∈ convexHull ℝ (V₀ : Set E2) := himg ▸ ⟨z, hz, rfl⟩
    have h2 := hc _ h1
    have h3 : (2 • c - (z + c)) = -z + c := by rw [two_nsmul]; abel
    rw [h3, ← himg] at h2
    obtain ⟨w, hw, hwz⟩ := h2
    have : w = -z := add_right_cancel hwz
    rwa [← this]
  set E := V₁.filter (fun v => v ∈ P₁.extremePoints ℝ) with hE
  have hEset : (E : Set E2) = P₁.extremePoints ℝ := by
    ext v
    simp only [hE, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨extremePoints_convexHull_subset h, h⟩⟩
  have hEhull : convexHull ℝ (E : Set E2) = P₁ := by
    rw [hEset]; exact convexHull_extremePoints_finset V₁
  have hEsym : ∀ v ∈ E, -v ∈ E := by
    intro v hv
    have hv' : v ∈ P₁.extremePoints ℝ := by rw [← hEset]; exact hv
    rw [← Finset.mem_coe, hEset]
    exact neg_mem_extremePoints hP₁sym hv'
  have hEext : ∀ v ∈ E, v ∈ (convexHull ℝ (E : Set E2)).extremePoints ℝ := by
    rw [hEhull]
    intro v hv
    rw [← hEset]
    exact hv
  have hgood := good_convexHull_of_symm E.card E le_rfl hEsym hEext
  rw [hEhull] at hgood
  have h2 := hgood.image_affine (ContinuousLinearEquiv.refl ℝ E2) c
  have hfun : (fun x => (ContinuousLinearEquiv.refl ℝ E2) x + c) = fun x => x + c := rfl
  rw [hfun, himg] at h2
  exact h2.admits

end RieszBases
