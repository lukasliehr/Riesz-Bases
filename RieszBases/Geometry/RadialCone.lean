module

public import Mathlib

@[expose] public section

/-!
# Radial cones and polytopes

For a convex set `C` and `x ∈ C`, the radial cone `radialCone C x` is the set of directions `v`
such that `x + t • v ∈ C` for some `t > 0`.

The theorem `exists_finset_eq_convexHull_of_isClosed_radialCone` shows that a compact
convex set in a finite-dimensional real inner product space is the convex hull of a
finite set if all its radial cones are closed.

The proof is by induction on the dimension of the affine span. At a point `x`, the radial cone
`C` splits into its lineality space `L` and the pointed cone `C' = C ∩ Lᗮ`. A vector `b` with
`⟪b, w⟫ ≥ c ‖w‖` on `C'` gives the compact base `B = {w ∈ C' | ⟪b, w⟫ = 1}` of smaller dimension,
whose radial cones are closed. By induction, `B` is the convex hull of a finite set, which shows
that `C` is locally the whole set `C - x` near `0`. Then the extreme points of the compact set are
isolated, hence finite, and the Krein–Milman theorem concludes.
-/

open Set Metric Module
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszBases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial cone of `C` at `x`: directions `v` with `x + t • v ∈ C` for some `t > 0`. -/
def radialCone (C : Set E) (x : E) : Set E := {v | ∃ t : ℝ, 0 < t ∧ x + t • v ∈ C}

section Basic

set_option autoImplicit false

variable {C : Set E} {x v w : E}

theorem zero_mem_radialCone (hx : x ∈ C) : (0 : E) ∈ radialCone C x :=
  ⟨1, one_pos, by simpa using hx⟩

/-- If `x + t • v ∈ C`, then `x + s • v ∈ C` for `0 ≤ s ≤ t`. -/
theorem add_smul_mem_of_le (hC : Convex ℝ C) (hx : x ∈ C) {t s : ℝ} (ht : x + t • v ∈ C)
    (hs0 : 0 ≤ s) (hst : s ≤ t) : x + s • v ∈ C := by
  rcases hs0.eq_or_lt with rfl | hs0
  · simpa using hx
  have htpos : 0 < t := hs0.trans_le hst
  have := hC.add_smul_mem hx ht (t := s / t) ⟨div_nonneg hs0.le htpos.le, div_le_one_of_le₀ hst htpos.le⟩
  rwa [smul_smul, div_mul_cancel₀ _ htpos.ne'] at this

theorem smul_mem_radialCone (hv : v ∈ radialCone C x) {a : ℝ} (ha : 0 < a) :
    a • v ∈ radialCone C x := by
  obtain ⟨t, ht, htv⟩ := hv
  exact ⟨t / a, div_pos ht ha, by rwa [smul_smul, div_mul_cancel₀ _ ha.ne']⟩

theorem smul_mem_radialCone' (hx : x ∈ C) (hv : v ∈ radialCone C x) {a : ℝ} (ha : 0 ≤ a) :
    a • v ∈ radialCone C x := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using zero_mem_radialCone hx
  · exact smul_mem_radialCone hv ha

theorem add_mem_radialCone (hC : Convex ℝ C) (hx : x ∈ C) (hv : v ∈ radialCone C x)
    (hw : w ∈ radialCone C x) : v + w ∈ radialCone C x := by
  obtain ⟨t, ht, htv⟩ := hv
  obtain ⟨s, hs, hsw⟩ := hw
  set m := min t s with hm
  have hm0 : 0 < m := lt_min ht hs
  have h1 : x + m • v ∈ C := add_smul_mem_of_le hC hx htv hm0.le (min_le_left _ _)
  have h2 : x + m • w ∈ C := add_smul_mem_of_le hC hx hsw hm0.le (min_le_right _ _)
  refine ⟨m / 2, half_pos hm0, ?_⟩
  have := hC h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  convert this using 1
  module

theorem convex_radialCone (hC : Convex ℝ C) (hx : x ∈ C) : Convex ℝ (radialCone C x) := by
  intro v hv w hw a b ha hb _
  exact add_mem_radialCone hC hx (smul_mem_radialCone' hx hv ha) (smul_mem_radialCone' hx hw hb)

theorem sub_mem_radialCone {y : E} (hy : y ∈ C) : y - x ∈ radialCone C x :=
  ⟨1, one_pos, by simpa using hy⟩

/-- The radial cone at `x` lies in the direction of the affine span. -/
theorem radialCone_subset_direction (hx : x ∈ C) :
    radialCone C x ⊆ (affineSpan ℝ C).direction := by
  rintro v ⟨t, ht, htv⟩
  have h := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ htv) (mem_affineSpan ℝ hx)
  have h' : t • v ∈ (affineSpan ℝ C).direction := by simpa [vsub_eq_sub] using h
  simpa [smul_smul, ht.ne'] using (affineSpan ℝ C).direction.smul_mem t⁻¹ h'

/-- If `a, b ∈ C` and `0 < l ≤ 1`, then `R_a(C) ⊆ R_{l a + (1 - l) b}(C)`. -/
theorem radialCone_subset_of_combo (hC : Convex ℝ C) {a b : E} (hb : b ∈ C) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    radialCone C a ⊆ radialCone C (l • a + (1 - l) • b) := by
  rintro v ⟨t, ht, htv⟩
  refine ⟨l * t, mul_pos hl0 ht, ?_⟩
  have := hC htv hb (a := l) (b := 1 - l) hl0.le (by linarith) (by ring)
  convert this using 1
  module

/-- Appendix Lemma A.6: if `x + σ • p ∈ C` with `σ > 0`, then the radial cone at `p` of the radial
cone `R_x(C)` is the radial cone of `C` at `x + (σ / 2) • p`. -/
theorem radialCone_radialCone (hC : Convex ℝ C) (hx : x ∈ C) {p : E} {σ : ℝ} (hσ : 0 < σ)
    (hp : x + σ • p ∈ C) :
    radialCone (radialCone C x) p = radialCone C (x + (σ / 2) • p) := by
  ext v
  constructor
  · rintro ⟨t, ht, τ, hτ, hτv⟩
    set τ' := min τ (σ / 2) with hτ'_def
    have hτ'0 : 0 < τ' := lt_min hτ (half_pos hσ)
    have hτ'σ : τ' ≤ σ / 2 := min_le_right _ _
    have h1 : x + τ' • (p + t • v) ∈ C :=
      add_smul_mem_of_le hC hx hτv hτ'0.le (min_le_left _ _)
    have h2 : v ∈ radialCone C (x + τ' • p) :=
      ⟨τ' * t, mul_pos hτ'0 ht, by convert h1 using 1; module⟩
    have hσ' : 0 < σ - τ' := by linarith
    set l := (σ / 2) / (σ - τ') with hl_def
    have hl0 : 0 < l := div_pos (half_pos hσ) hσ'
    have hl1 : l ≤ 1 := (div_le_one hσ').2 (by linarith)
    have h3 := radialCone_subset_of_combo hC hp hl0 hl1 h2
    have heq : l • (x + τ' • p) + (1 - l) • (x + σ • p) = x + (σ / 2) • p := by
      have hcoef : l * τ' + (1 - l) * σ = σ / 2 := by
        rw [hl_def]; field_simp; ring
      calc l • (x + τ' • p) + (1 - l) • (x + σ • p)
          = x + (l * τ' + (1 - l) * σ) • p := by module
        _ = x + (σ / 2) • p := by rw [hcoef]
    rwa [heq] at h3
  · rintro ⟨t, ht, htv⟩
    refine ⟨t / (σ / 2), div_pos ht (half_pos hσ), σ / 2, half_pos hσ, ?_⟩
    have hc : (σ / 2) * (t / (σ / 2)) = t := by field_simp
    convert htv using 1
    rw [smul_add, smul_smul, hc, add_assoc]

/-- The lineality space `{v | v ∈ S ∧ -v ∈ S}` of a convex cone `S`, as a submodule. -/
def lineality (S : Set E) (h0 : (0 : E) ∈ S) (hadd : ∀ v ∈ S, ∀ w ∈ S, v + w ∈ S)
    (hsmul : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a • v ∈ S) : Submodule ℝ E where
  carrier := {v | v ∈ S ∧ -v ∈ S}
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    exact ⟨hadd v hv w hw, by rw [neg_add]; exact hadd _ hv' _ hw'⟩
  zero_mem' := ⟨h0, by simpa using h0⟩
  smul_mem' := by
    rintro a v ⟨hv, hv'⟩
    rcases le_total 0 a with ha | ha
    · exact ⟨hsmul v hv a ha, by rw [← smul_neg]; exact hsmul _ hv' a ha⟩
    · refine ⟨?_, ?_⟩
      · have := hsmul _ hv' (-a) (by linarith)
        rwa [smul_neg, neg_smul, neg_neg] at this
      · have := hsmul _ hv (-a) (by linarith)
        rwa [neg_smul] at this

end Basic

section Pointed

variable [FiniteDimensional ℝ E]

/-- A closed convex cone `S` with `S ∩ -S = {0}` admits `b` and `c > 0` with `c ‖w‖ ≤ ⟪b, w⟫` on
`S`. The vector `b` is an interior point of the dual cone, which is nonempty since `S` is
pointed. -/
theorem exists_inner_ge_of_pointed {S : Set E} (hcl : IsClosed S) (hcv : Convex ℝ S)
    (h0 : (0 : E) ∈ S) (hsmul : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a • v ∈ S)
    (hpt : ∀ v ∈ S, -v ∈ S → v = 0) :
    ∃ b : E, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ S, c * ‖w‖ ≤ ⟪b, w⟫ := by
  set D : Set E := {y | ∀ w ∈ S, 0 ≤ ⟪y, w⟫} with hD
  have hDconv : Convex ℝ D := by
    intro y hy z hz a b ha hb _ w hw
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    exact add_nonneg (mul_nonneg ha (hy w hw)) (mul_nonneg hb (hz w hw))
  have h0D : (0 : E) ∈ D := fun w _ => by simp
  -- Farkas: a vector that has nonnegative inner product with all of `D` lies in `S`.
  have hfarkas : ∀ a : E, (∀ y ∈ D, 0 ≤ ⟪y, a⟫) → a ∈ S := by
    intro a ha
    by_contra haS
    obtain ⟨f, u, v, hfa, huv, hfS⟩ := geometric_hahn_banach_compact_closed (convex_singleton a)
      isCompact_singleton hcv hcl (Set.disjoint_singleton_left.2 haS)
    have hv0 : v < 0 := by simpa using hfS 0 h0
    have hfnonneg : ∀ w ∈ S, 0 ≤ f w := by
      intro w hw
      by_contra hneg
      push Not at hneg
      obtain ⟨n, hn⟩ := exists_nat_gt (v / f w)
      have hn' : (n : ℝ) * f w < v := by
        rwa [div_lt_iff_of_neg hneg] at hn
      have := hfS _ (hsmul w hw n (Nat.cast_nonneg n))
      rw [map_smul, smul_eq_mul] at this
      linarith
    set y := (InnerProductSpace.toDual ℝ E).symm f with hy
    have hyD : y ∈ D := fun w hw => by
      rw [hy, InnerProductSpace.toDual_symm_apply]; exact hfnonneg w hw
    have := ha y hyD
    rw [hy, InnerProductSpace.toDual_symm_apply] at this
    have hfa' := hfa a rfl
    linarith
  -- The dual cone has nonempty interior.
  have hint : (interior D).Nonempty := by
    by_contra hempty
    rw [hDconv.interior_nonempty_iff_affineSpan_eq_top] at hempty
    have hdir : (affineSpan ℝ D).direction ≠ ⊤ := by
      intro htop
      exact hempty ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ((affineSpan_nonempty (k := ℝ)).2 ⟨0, h0D⟩)).1 htop)
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt Submodule.orthogonal_eq_bot_iff.1 hdir)
    have hDdir : ∀ y ∈ D, ⟪y, a⟫ = 0 := by
      intro y hy
      have hy' : y ∈ (affineSpan ℝ D).direction := by
        have := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy) (mem_affineSpan ℝ h0D)
        simpa using this
      exact Submodule.inner_right_of_mem_orthogonal hy' ha
    have haS : a ∈ S := hfarkas a fun y hy => (hDdir y hy).ge
    have haS' : -a ∈ S := hfarkas (-a) fun y hy => by rw [inner_neg_right, hDdir y hy, neg_zero]
    exact ha0 (hpt a haS haS')
  obtain ⟨b, hb⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior b hb
  refine ⟨b, ε / 2, half_pos hε, fun w hw => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hmem : b - (ε / 2 / ‖w‖) • w ∈ D := by
    apply interior_subset
    apply hball
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (half_pos hε) hwn), div_mul_cancel₀ _ hwn.ne']
    linarith
  have := hmem w hw
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
  have h2 : ε / 2 / ‖w‖ * ‖w‖ ^ 2 = ε / 2 * ‖w‖ := by field_simp
  linarith

end Pointed


section Helpers

/-- A combination `∑ μ_i u_i` with `μ_i ≥ 0`, `∑ μ_i ≤ 1` of points of a convex set containing
`0` lies in the set. -/
theorem sum_smul_mem_of_zero_mem {S : Set E} (hS : Convex ℝ S) (h0 : (0 : E) ∈ S) {ι : Type*}
    (t : Finset ι) (μ : ι → ℝ) (u : ι → E) (hμ : ∀ i ∈ t, 0 ≤ μ i) (hsum : ∑ i ∈ t, μ i ≤ 1)
    (hu : ∀ i ∈ t, u i ∈ S) : ∑ i ∈ t, μ i • u i ∈ S := by
  set M := ∑ i ∈ t, μ i with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg hμ
  rcases hM0.eq_or_lt with hM0' | hMpos
  · have hall : ∀ i ∈ t, μ i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hμ).1 hM0'.symm
    rw [Finset.sum_eq_zero (fun i hi => by rw [hall i hi, zero_smul])]
    exact h0
  · have hin : ∑ i ∈ t, (μ i / M) • u i ∈ S :=
      hS.sum_mem (fun i hi => div_nonneg (hμ i hi) hM0)
        (by rw [← Finset.sum_div, div_self hMpos.ne']) hu
    have := hS.smul_mem_of_zero_mem h0 hin ⟨hM0, hsum⟩
    convert this using 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_div_cancel₀ _ hMpos.ne']

/-- Finitely many directions of the radial cone admit a common step. -/
theorem exists_pos_add_smul_mem {K : Set E} (hK : Convex ℝ K) {x : E} (hx : x ∈ K)
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ radialCone K x) :
    ∃ s : ℝ, 0 < s ∧ ∀ u ∈ U, x + s • u ∈ K := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a U ha ih =>
    obtain ⟨s, hs, hsU⟩ := ih (fun u hu => hU u (Finset.mem_insert_of_mem hu))
    obtain ⟨t, ht, hta⟩ := hU a (Finset.mem_insert_self a U)
    refine ⟨min s t, lt_min hs ht, fun u hu => ?_⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact add_smul_mem_of_le hK hx hta (lt_min hs ht).le (min_le_right _ _)
    · exact add_smul_mem_of_le hK hx (hsU u hu) (lt_min hs ht).le (min_le_left _ _)

end Helpers

section Main

variable [FiniteDimensional ℝ E]

/-- Local conicity at `x`, given the statement for compact convex sets of smaller dimension. -/
theorem locally_conical {K : Set E} (hcv : Convex ℝ K) (hcl : ∀ x ∈ K, IsClosed (radialCone K x))
    (IH : ∀ B : Set E, IsCompact B → Convex ℝ B → (∀ p ∈ B, IsClosed (radialCone B p)) →
      finrank ℝ (affineSpan ℝ B).direction < finrank ℝ (affineSpan ℝ K).direction →
      ∃ W : Finset E, B = convexHull ℝ ↑W)
    {x : E} (hx : x ∈ K) : ∃ r > 0, ∀ w ∈ radialCone K x, ‖w‖ < r → x + w ∈ K := by
  classical
  set C := radialCone K x with hC_def
  have hC0 : (0 : E) ∈ C := zero_mem_radialCone hx
  have hCadd : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C := fun v hv w hw => add_mem_radialCone hcv hx hv hw
  have hCsmul : ∀ v ∈ C, ∀ a : ℝ, 0 ≤ a → a • v ∈ C :=
    fun v hv a ha => smul_mem_radialCone' hx hv ha
  have hCconv : Convex ℝ C := convex_radialCone hcv hx
  have hCcl : IsClosed C := hcl x hx
  set L := lineality C hC0 hCadd hCsmul with hL_def
  have hmemL : ∀ v, v ∈ L ↔ v ∈ C ∧ -v ∈ C := fun v => Iff.rfl
  set C' := C ∩ (Lᗮ : Set E) with hC'_def
  have hC'cl : IsClosed C' := hCcl.inter (Submodule.isClosed_orthogonal L)
  have hC'conv : Convex ℝ C' := hCconv.inter (Lᗮ).convex
  have hC'0 : (0 : E) ∈ C' := ⟨hC0, Lᗮ.zero_mem⟩
  have hC'smul : ∀ v ∈ C', ∀ a : ℝ, 0 ≤ a → a • v ∈ C' :=
    fun v hv a ha => ⟨hCsmul v hv.1 a ha, Lᗮ.smul_mem a hv.2⟩
  have hC'pt : ∀ v ∈ C', -v ∈ C' → v = 0 := by
    intro v hv hv'
    have hvL : v ∈ L := (hmemL v).2 ⟨hv.1, hv'.1⟩
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hvL hv.2)
  obtain ⟨b, c, hc, hbc⟩ := exists_inner_ge_of_pointed hC'cl hC'conv hC'0 hC'smul hC'pt
  set B : Set E := {w | w ∈ C' ∧ ⟪b, w⟫ = 1} with hB_def
  have hBC : ∀ w ∈ B, w ∈ C := fun w hw => hw.1.1
  have hCdir : C ⊆ (affineSpan ℝ K).direction := radialCone_subset_direction hx
  have hBW : ∃ W : Finset E, B = convexHull ℝ ↑W := by
    rcases B.eq_empty_or_nonempty with hBe | ⟨w₀, hw₀⟩
    · exact ⟨∅, by simp [hBe]⟩
    apply IH B
    · apply Metric.isCompact_of_isClosed_isBounded
      · exact hC'cl.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      · rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨1 / c, fun w hw => ?_⟩
        rw [mem_closedBall, dist_zero_right, le_div_iff₀ hc]
        have := hbc w hw.1
        rw [hw.2] at this
        linarith
    · intro v hv w hw a a' ha ha' haa'
      refine ⟨hC'conv hv.1 hw.1 ha ha' haa', ?_⟩
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hv.2, hw.2]
      linarith
    · intro p hp
      obtain ⟨σ, hσ, hσp⟩ := hp.1.1
      have hRp : radialCone C p = radialCone K (x + (σ / 2) • p) :=
        radialCone_radialCone hcv hx hσ hσp
      have hRcl : IsClosed (radialCone C p) := by
        rw [hRp]
        exact hcl _ (add_smul_mem_of_le hcv hx hσp (half_pos hσ).le (by linarith))
      have heq : radialCone B p = radialCone C p ∩ ((Lᗮ : Set E) ∩ {v | ⟪b, v⟫ = 0}) := by
        ext v
        constructor
        · rintro ⟨t, ht, htv⟩
          refine ⟨⟨t, ht, htv.1.1⟩, ?_, ?_⟩
          · have h1 : p + t • v - p ∈ Lᗮ := Lᗮ.sub_mem htv.1.2 hp.1.2
            rw [add_sub_cancel_left] at h1
            exact (Lᗮ.smul_mem_iff ht.ne').1 h1
          · have h2 := htv.2
            rw [inner_add_right, hp.2, real_inner_smul_right] at h2
            have : t * ⟪b, v⟫ = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_left ht.ne'
        · rintro ⟨⟨t, ht, htv⟩, hvL, hvb⟩
          refine ⟨t, ht, ⟨htv, Lᗮ.add_mem hp.1.2 (Lᗮ.smul_mem t hvL)⟩, ?_⟩
          have hvb' : ⟪b, v⟫ = 0 := hvb
          rw [inner_add_right, hp.2, real_inner_smul_right, hvb', mul_zero, add_zero]
      rw [heq]
      exact hRcl.inter ((Submodule.isClosed_orthogonal L).inter
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
    · -- the dimension drops
      rw [direction_affineSpan, direction_affineSpan]
      have hle : vectorSpan ℝ B ≤ vectorSpan ℝ K := by
        rw [← direction_affineSpan ℝ K]
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨p, hp, q, hq, rfl⟩
        exact (affineSpan ℝ K).direction.sub_mem (hCdir (hBC p hp)) (hCdir (hBC q hq))
      have hker : ∀ y ∈ vectorSpan ℝ B, ⟪b, y⟫ = 0 := by
        intro y hy
        rw [vectorSpan_def] at hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨p, hp, q, hq, rfl⟩ := hz
          show ⟪b, p -ᵥ q⟫ = 0
          rw [vsub_eq_sub, inner_sub_right, hp.2, hq.2, sub_self]
        | zero => simp
        | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
        | smul a y _ hy => rw [real_inner_smul_right, hy, mul_zero]
      have hw₀K : w₀ ∈ vectorSpan ℝ K := by
        rw [← direction_affineSpan]; exact hCdir (hBC w₀ hw₀)
      have hw₀B : w₀ ∉ vectorSpan ℝ B := fun h => by
        have := hker w₀ h
        rw [hw₀.2] at this
        exact one_ne_zero this
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun h => hw₀B (h ▸ hw₀K))
  obtain ⟨W, hW⟩ := hBW
  -- an orthonormal basis of the lineality space
  set m := finrank ℝ L with hm
  set ob := stdOrthonormalBasis ℝ L with hob
  have hobC : ∀ j, (ob j : E) ∈ C := fun j => ((hmemL _).1 (ob j).2).1
  have hobC' : ∀ j, -(ob j : E) ∈ C := fun j => ((hmemL _).1 (ob j).2).2
  have hWC : ∀ u ∈ W, u ∈ C := fun u hu => hBC u (hW ▸ subset_convexHull ℝ _ hu)
  set U : Finset E := W ∪ (Finset.univ.image fun j => (ob j : E)) ∪
    (Finset.univ.image fun j => -(ob j : E)) with hU_def
  have hU : ∀ u ∈ U, u ∈ C := by
    intro u hu
    simp only [hU_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with (hu | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact hWC u hu
    · exact hobC j
    · exact hobC' j
  obtain ⟨s, hs, hsU⟩ := exists_pos_add_smul_mem hcv hx U hU
  have hsB : ∀ p ∈ B, x + s • p ∈ K := by
    have hconv : Convex ℝ {p : E | x + s • p ∈ K} := by
      intro p hp q hq a a' ha ha' haa'
      have := hcv hp hq ha ha' haa'
      simp only [mem_ofPred_eq]
      obtain rfl : a' = 1 - a := by linarith
      convert this using 1
      module
    rw [hW]
    exact convexHull_min (fun u hu => hsU u (by simp [hU_def, Finset.mem_coe.1 hu])) hconv
  have hden : 0 < (m : ℝ) + ‖b‖ + 1 := by positivity
  refine ⟨s / ((m : ℝ) + ‖b‖ + 1), div_pos hs hden, fun w hw hwr => ?_⟩
  -- decompose `w = ℓ + c'` with `ℓ ∈ L` and `c' ∈ C'`
  set ℓ := L.starProjection w with hℓ_def
  have hℓL : ℓ ∈ L := L.starProjection_apply_mem w
  set c' := w - ℓ with hc'_def
  have hc'C : c' ∈ C := by
    rw [hc'_def, sub_eq_add_neg]
    exact hCadd w hw _ ((hmemL ℓ).1 hℓL).2
  have hc'L : c' ∈ Lᗮ := L.sub_starProjection_mem_orthogonal w
  have hc'C' : c' ∈ C' := ⟨hc'C, hc'L⟩
  have hwdec : w = ℓ + c' := by rw [hc'_def]; abel
  have horth : ⟪ℓ, c'⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hℓL hc'L
  have hnorm : ‖w‖ ^ 2 = ‖ℓ‖ ^ 2 + ‖c'‖ ^ 2 := by
    rw [hwdec, norm_add_sq_real, horth]; ring
  have hℓw : ‖ℓ‖ ≤ ‖w‖ := by nlinarith [norm_nonneg ℓ, norm_nonneg w, norm_nonneg c']
  have hc'w : ‖c'‖ ≤ ‖w‖ := by nlinarith [norm_nonneg ℓ, norm_nonneg w, norm_nonneg c']
  set τ := ⟪b, c'⟫ with hτ_def
  have hτ0 : 0 ≤ τ := le_trans (mul_nonneg hc.le (norm_nonneg _)) (hbc c' hc'C')
  have hτle : τ ≤ ‖b‖ * ‖w‖ :=
    (real_inner_le_norm b c').trans (mul_le_mul_of_nonneg_left hc'w (norm_nonneg b))
  set p' : E := if c' = 0 then 0 else τ⁻¹ • c' with hp'_def
  have hp'K : x + s • p' ∈ K := by
    by_cases h : c' = 0
    · simp only [hp'_def, h, ite_true, smul_zero, add_zero]; exact hx
    · have hτpos : 0 < τ := lt_of_lt_of_le (mul_pos hc (norm_pos_iff.2 h)) (hbc c' hc'C')
      have hp'B : p' ∈ B := by
        simp only [hp'_def, h, ite_false]
        refine ⟨hC'smul c' hc'C' τ⁻¹ (inv_nonneg.2 hτ0), ?_⟩
        rw [real_inner_smul_right, ← hτ_def, inv_mul_cancel₀ hτpos.ne']
      exact hsB p' hp'B
  have hτp' : τ • p' = c' := by
    by_cases h : c' = 0
    · simp [hp'_def, h]
    · have hτpos : 0 < τ := lt_of_lt_of_le (mul_pos hc (norm_pos_iff.2 h)) (hbc c' hc'C')
      simp only [hp'_def, h, ite_false, smul_smul, mul_inv_cancel₀ hτpos.ne', one_smul]
  -- coordinates of `ℓ`
  set lam : Fin m → ℝ := fun j => ⟪(ob j : E), ℓ⟫ with hlam_def
  have hℓsum : ∑ j, lam j • (ob j : E) = ℓ := by
    have := congrArg Subtype.val (ob.sum_repr' ⟨ℓ, hℓL⟩)
    simpa [hlam_def, Submodule.coe_inner] using this
  have hlam_le : ∀ j, |lam j| ≤ ‖ℓ‖ := by
    intro j
    have h1 := abs_real_inner_le_norm (ob j : E) ℓ
    have h2 : ‖(ob j : E)‖ = 1 := ob.orthonormal.1 j
    rwa [h2, one_mul] at h1
  set dir : Fin m → E := fun j => if 0 ≤ lam j then (ob j : E) else -(ob j : E) with hdir_def
  have hdirK : ∀ j, x + s • dir j ∈ K := by
    intro j
    by_cases h : 0 ≤ lam j
    · simp only [hdir_def, h, ite_true]
      exact hsU _ (by simp [hU_def])
    · simp only [hdir_def, h, ite_false]
      exact hsU _ (by simp [hU_def])
  have habs : ∀ j, |lam j| • dir j = lam j • (ob j : E) := by
    intro j
    by_cases h : 0 ≤ lam j
    · simp [hdir_def, h, abs_of_nonneg h]
    · simp [hdir_def, h, abs_of_neg (not_le.1 h)]
  -- the convex combination
  set μ : Option (Fin m) → ℝ := fun i => Option.elim i (τ / s) (fun j => |lam j| / s) with hμ_def
  set u : Option (Fin m) → E := fun i => Option.elim i (s • p') (fun j => s • dir j) with hu_def
  have hS : Convex ℝ {v : E | x + v ∈ K} := by
    intro p hp q hq a a' ha ha' haa'
    have := hcv hp hq ha ha' haa'
    simp only [mem_ofPred_eq]
    obtain rfl : a' = 1 - a := by linarith
    convert this using 1
    module
  have hsum_le : ∑ i, μ i ≤ 1 := by
    rw [Fintype.sum_option]
    simp only [hμ_def, Option.elim]
    have h1 : ∑ j : Fin m, |lam j| / s ≤ m * ‖w‖ / s := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ hs.le
      calc ∑ j : Fin m, |lam j| ≤ ∑ _j : Fin m, ‖w‖ :=
            Finset.sum_le_sum fun j _ => (hlam_le j).trans hℓw
        _ = m * ‖w‖ := by simp
    have h2 : τ / s ≤ ‖b‖ * ‖w‖ / s := div_le_div_of_nonneg_right hτle hs.le
    have h3 : ((m : ℝ) + ‖b‖) * ‖w‖ ≤ s := by
      have := (lt_div_iff₀ hden).1 hwr
      nlinarith [norm_nonneg w]
    have : τ / s + ∑ j : Fin m, |lam j| / s ≤ ((m : ℝ) + ‖b‖) * ‖w‖ / s := by
      calc τ / s + ∑ j : Fin m, |lam j| / s ≤ ‖b‖ * ‖w‖ / s + m * ‖w‖ / s := add_le_add h2 h1
        _ = ((m : ℝ) + ‖b‖) * ‖w‖ / s := by ring
    exact this.trans ((div_le_one hs).2 h3)
  have hmem := sum_smul_mem_of_zero_mem hS (by simpa using hx) Finset.univ μ u
    (fun i _ => by
      cases i with
      | none => exact div_nonneg hτ0 hs.le
      | some j => exact div_nonneg (abs_nonneg _) hs.le)
    hsum_le
    (fun i _ => by
      cases i with
      | none => exact hp'K
      | some j => exact hdirK j)
  have hval : ∑ i, μ i • u i = w := by
    rw [Fintype.sum_option]
    simp only [hμ_def, hu_def, Option.elim]
    have hs0 : s ≠ 0 := hs.ne'
    have e1 : (τ / s) • (s • p') = c' := by
      rw [smul_smul, div_mul_cancel₀ _ hs0, hτp']
    have e2 : ∀ j, (|lam j| / s) • (s • dir j) = lam j • (ob j : E) := by
      intro j; rw [smul_smul, div_mul_cancel₀ _ hs0, habs]
    rw [e1, Finset.sum_congr rfl fun j _ => e2 j, hℓsum, hwdec, add_comm]
  rw [hval] at hmem
  exact hmem

omit [FiniteDimensional ℝ E] in
/-- If a compact convex set is locally conical at every point, then it has finitely many extreme
points and is the convex hull of a finite set (Appendix Lemma A.8). -/
theorem exists_finset_eq_convexHull_of_locally_conical {K : Set E} (hc : IsCompact K)
    (hcv : Convex ℝ K)
    (hloc : ∀ x ∈ K, ∃ r > 0, ∀ w ∈ radialCone K x, ‖w‖ < r → x + w ∈ K) :
    ∃ V : Finset E, K = convexHull ℝ ↑V := by
  classical
  choose! r hr hrK using hloc
  obtain ⟨t, htK, hcover⟩ := hc.elim_nhds_subcover (fun x => ball x (r x))
    (fun x hx => ball_mem_nhds x (hr x hx))
  have hext : K.extremePoints ℝ ⊆ ↑t := by
    intro e he
    obtain ⟨heK, hext⟩ := mem_extremePoints.1 he
    obtain ⟨x, hxt, hex⟩ := mem_iUnion₂.1 (hcover heK)
    have hxK := htK x hxt
    by_contra hne
    have hxe : x ≠ e := fun h => hne (h ▸ hxt)
    set w := e - x with hw_def
    have hw0 : w ≠ 0 := sub_ne_zero.2 (Ne.symm hxe)
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hwr : ‖w‖ < r x := by rw [mem_ball, dist_eq_norm] at hex; exact hex
    set a := (1 + r x / ‖w‖) / 2 with ha_def
    have hra : 1 < r x / ‖w‖ := (one_lt_div hwn).2 hwr
    have ha1 : 1 < a := by rw [ha_def]; linarith
    have haw : ‖a • w‖ < r x := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have : a * ‖w‖ = (‖w‖ + r x) / 2 := by
        rw [ha_def]; field_simp
      rw [this]; linarith
    have hawK : x + a • w ∈ K :=
      hrK x hxK _ (smul_mem_radialCone (sub_mem_radialCone heK) (by linarith)) haw
    have hseg : e ∈ openSegment ℝ x (x + a • w) := by
      refine ⟨1 - 1 / a, 1 / a, by
        have : 1 / a < 1 := (div_lt_one (by linarith)).2 ha1
        linarith, div_pos one_pos (by linarith), by ring, ?_⟩
      rw [smul_add, smul_smul, one_div, inv_mul_cancel₀ (by linarith), one_smul, ← add_assoc,
        ← add_smul]
      rw [hw_def]
      simp
    exact hxe (hext x hxK _ hawK hseg).1
  have hfin : (K.extremePoints ℝ).Finite := t.finite_toSet.subset hext
  refine ⟨hfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have hKM := closure_convexHull_extremePoints hc hcv
  rw [(hfin.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at hKM
  exact hKM.symm

/-- **Appendix Theorem A.5.** A compact convex set all of whose radial cones are closed is the
convex hull of a finite set. -/
theorem exists_finset_eq_convexHull_of_isClosed_radialCone {K : Set E} (hc : IsCompact K)
    (hcv : Convex ℝ K) (hcl : ∀ x ∈ K, IsClosed (radialCone K x)) :
    ∃ V : Finset E, K = convexHull ℝ ↑V := by
  suffices h : ∀ n : ℕ, ∀ K : Set E, IsCompact K → Convex ℝ K →
      (∀ x ∈ K, IsClosed (radialCone K x)) → finrank ℝ (affineSpan ℝ K).direction = n →
      ∃ V : Finset E, K = convexHull ℝ ↑V from h _ K hc hcv hcl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hc hcv hcl hn
    apply exists_finset_eq_convexHull_of_locally_conical hc hcv
    intro x hx
    exact locally_conical hcv hcl
      (fun B hBc hBcv hBcl hdim => ih _ (hn ▸ hdim) B hBc hBcv hBcl rfl) hx

end Main

end RieszBases
