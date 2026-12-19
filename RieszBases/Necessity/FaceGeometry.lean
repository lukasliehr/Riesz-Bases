module

public import RieszBases.Geometry.ConvexBody
public import RieszBases.Necessity.Cones

@[expose] public section

/-!
# The boundary of a convex body in the direction `x₀`

* `convex_eventually_or_gt`, `convex_eventually_or_lt`: a convex subset of `ℝ` either contains or
  misses a one-sided neighbourhood of a point;
* `mem_and_forall_lt_notMem`, `mem_and_forall_gt_notMem` (`lem:bdry` (2)): a point whose vertical
  line enters `int K` just above (below) height `h` and misses it just below (above) is a lower
  (upper) boundary point at height `h`;
* `mem_frontier_lowerTail`, `mem_frontier_upperTail` (`lem:bdry` (1)): lower boundary points at a
  height `h > min x₀` lie on the frontier of the convex set `tail (K ∩ {x₀ ≤ h})`;
* `eventually_consE_mem_interior` (`lem:bdry` (3)): above every interior point of the bottom
  section, the vertical line enters `int K`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal Pointwise

namespace RieszBases

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ### Convex subsets of the line -/

theorem convex_eventually_or_gt {I : Set ℝ} (hI : Convex ℝ I) (r : ℝ) :
    (∀ᶠ a in 𝓝[>] r, a ∈ I) ∨ (∀ᶠ a in 𝓝[>] r, a ∉ I) := by
  by_cases h : ∃ᶠ a in 𝓝[>] r, a ∈ I
  · left
    obtain ⟨p, hpI, hp⟩ := (h.and_eventually self_mem_nhdsWithin).exists
    have hsub : Ioo r p ⊆ I := by
      intro q hq
      obtain ⟨a, haI, ha⟩ := (h.and_eventually (Ioo_mem_nhdsGT hq.1)).exists
      exact (convex_iff_ordConnected.1 hI).out haI hpI ⟨ha.2.le, hq.2.le⟩
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT hp) hsub
  · right
    exact not_frequently.1 h

theorem convex_eventually_or_lt {I : Set ℝ} (hI : Convex ℝ I) (r : ℝ) :
    (∀ᶠ a in 𝓝[<] r, a ∈ I) ∨ (∀ᶠ a in 𝓝[<] r, a ∉ I) := by
  by_cases h : ∃ᶠ a in 𝓝[<] r, a ∈ I
  · left
    obtain ⟨p, hpI, hp⟩ := (h.and_eventually self_mem_nhdsWithin).exists
    have hsub : Ioo p r ⊆ I := by
      intro q hq
      obtain ⟨a, haI, ha⟩ := (h.and_eventually (Ioo_mem_nhdsLT hq.2)).exists
      exact (convex_iff_ordConnected.1 hI).out hpI haI ⟨hq.1.le, ha.1.le⟩
    exact Filter.mem_of_superset (Ioo_mem_nhdsLT hp) hsub
  · right
    exact not_frequently.1 h

/-- Along a sequence tending to `l`, membership is eventually decided by the dichotomy. -/
theorem eventually_iff_of_tendsto {I : Set ℝ} {l : Filter ℝ} [l.NeBot]
    (h : (∀ᶠ a in l, a ∈ I) ∨ (∀ᶠ a in l, a ∉ I)) {u : ℕ → ℝ} (hu : Tendsto u atTop l) :
    ∀ᶠ j in atTop, (u j ∈ I ↔ ∀ᶠ a in l, a ∈ I) := by
  rcases h with h | h
  · filter_upwards [hu.eventually h] with j hj
    exact ⟨fun _ => h, fun _ => hj⟩
  · have hn : ¬ ∀ᶠ a in l, a ∈ I := fun h' =>
      (h'.and h).exists.elim fun a ha => ha.2 ha.1
    filter_upwards [hu.eventually h] with j hj
    exact ⟨fun h' => absurd h' hj, fun h' => absurd h' hn⟩

theorem convex_setOf_consE_add_mem {U : Set (E^(n + 1))} (hU : Convex ℝ U) (z : E^n)
    (w : E^(n + 1)) : Convex ℝ {a : ℝ | consE a z + w ∈ U} := by
  intro a ha b hb s t hs ht hst
  have e : consE (s • a + t • b) z + w = s • (consE a z + w) + t • (consE b z + w) := by
    refine ext_consE ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, consE_apply_zero, smul_eq_mul]
      linear_combination (-(w 0)) * hst
    · simp only [tailE_add, tailE_smul, tailE_consE]
      rw [← add_smul, hst, one_smul]
  show consE (s • a + t • b) z + w ∈ U
  rw [e]
  exact hU ha hb hs ht hst

theorem consE_add_smul_e0 (a t : ℝ) (p : E^n) : consE a p + t • e0 = consE (a + t) p := by
  refine ext_consE ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, consE_apply_zero, e0_apply_zero, smul_eq_mul,
      mul_one]
  · rw [tailE_add, tailE_smul, tailE_e0, smul_zero, add_zero, tailE_consE, tailE_consE]

theorem continuous_consE_left (p : E^n) : Continuous fun b : ℝ => consE b p :=
  continuous_consE.comp (continuous_id.prodMk continuous_const)

/-! ### Boundary points -/

variable {K : Set (E^(n + 1))}

theorem botE_lt_of_mem_interior (hK : IsConvexBody K) {q : E^(n + 1)} (hq : q ∈ interior K) :
    botE K < q 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior q hq
  have h2 : q - (r / 2) • e0 ∈ K := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_e0,
      mul_one, Real.norm_of_nonneg (by positivity)]
    linarith))
  have a2 := hK.botE_le h2
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0_apply_zero, mul_one] at a2
  linarith

theorem lt_topE_of_mem_interior (hK : IsConvexBody K) {q : E^(n + 1)} (hq : q ∈ interior K) :
    q 0 < topE K := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior q hq
  have h1 : q + (r / 2) • e0 ∈ K := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e0,
      mul_one, Real.norm_of_nonneg (by positivity)]
    linarith))
  have a1 := hK.le_topE h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_apply_zero, mul_one] at a1
  linarith

/-- `lem:bdry` (2), lower version. -/
theorem mem_and_forall_lt_notMem (hK : IsConvexBody K) {h : ℝ} {p : E^n}
    (h1 : ∀ᶠ b in 𝓝[>] h, consE b p ∈ interior K) (h2 : ∀ᶠ b in 𝓝[<] h, consE b p ∉ interior K) :
    consE h p ∈ K ∧ ∀ b < h, consE b p ∉ K := by
  refine ⟨?_, fun b hb hbK => ?_⟩
  · refine hK.1.isClosed.mem_of_tendsto
      (((continuous_consE_left p).tendsto h).mono_left (nhdsWithin_le_nhds (s := Ioi h))) ?_
    exact h1.mono fun b hb => interior_subset hb
  · obtain ⟨b₁, hb₁, hb₁h⟩ := (h1.and (self_mem_nhdsWithin : Ioi h ∈ 𝓝[>] h)).exists
    have hb₁h' : h < b₁ := hb₁h
    have hin : ∀ c ∈ Ioo b h, consE c p ∈ interior K := by
      intro c hc
      have := add_smul_mem_interior_of_le hK.2.1 (subset_closure hbK) (u := e0)
        (t := b₁ - b) (t' := c - b) (by rwa [consE_add_smul_e0, add_sub_cancel])
        (by linarith [hc.1]) (by linarith [hc.2])
      rwa [consE_add_smul_e0, add_sub_cancel] at this
    obtain ⟨c, hc1, hc2⟩ := (h2.and (Ioo_mem_nhdsLT hb)).exists
    exact hc1 (hin c hc2)

/-- `lem:bdry` (2), upper version. -/
theorem mem_and_forall_gt_notMem (hK : IsConvexBody K) {h : ℝ} {p : E^n}
    (h1 : ∀ᶠ b in 𝓝[<] h, consE b p ∈ interior K) (h2 : ∀ᶠ b in 𝓝[>] h, consE b p ∉ interior K) :
    consE h p ∈ K ∧ ∀ b > h, consE b p ∉ K := by
  refine ⟨?_, fun b hb hbK => ?_⟩
  · refine hK.1.isClosed.mem_of_tendsto
      (((continuous_consE_left p).tendsto h).mono_left (nhdsWithin_le_nhds (s := Iio h))) ?_
    exact h1.mono fun b hb => interior_subset hb
  · obtain ⟨b₁, hb₁, hb₁h⟩ := (h1.and (self_mem_nhdsWithin : Iio h ∈ 𝓝[<] h)).exists
    have hb₁h' : b₁ < h := hb₁h
    have e : ∀ s : ℝ, consE b p + s • (-e0) = consE (b - s) p := fun s => by
      rw [smul_neg, ← neg_smul, consE_add_smul_e0, sub_eq_add_neg]
    have hin : ∀ c ∈ Ioo h b, consE c p ∈ interior K := by
      intro c hc
      have := add_smul_mem_interior_of_le hK.2.1 (subset_closure hbK) (u := -e0)
        (t := b - b₁) (t' := b - c) (by rwa [e, sub_sub_cancel])
        (by linarith [hc.2]) (by linarith [hc.1])
      rwa [e, sub_sub_cancel] at this
    obtain ⟨c, hc1, hc2⟩ := (h2.and (Ioo_mem_nhdsGT hb)).exists
    exact hc1 (hin c hc2)

/-- The part of `K` below height `h`, projected to `ℝ^n`. -/
def lowerTail (K : Set (E^(n + 1))) (h : ℝ) : Set (E^n) := tailE '' (K ∩ {x | x 0 ≤ h})

/-- The part of `K` above height `h`, projected to `ℝ^n`. -/
def upperTail (K : Set (E^(n + 1))) (h : ℝ) : Set (E^n) := tailE '' (K ∩ {x | h ≤ x 0})

theorem convex_coord_le (h : ℝ) : Convex ℝ {x : E^(n + 1) | x 0 ≤ h} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem convex_le_coord (h : ℝ) : Convex ℝ {x : E^(n + 1) | h ≤ x 0} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem convex_lowerTail (hK : Convex ℝ K) (h : ℝ) : Convex ℝ (lowerTail K h) :=
  (hK.inter (convex_coord_le h)).linear_image tailL

theorem convex_upperTail (hK : Convex ℝ K) (h : ℝ) : Convex ℝ (upperTail K h) :=
  (hK.inter (convex_le_coord h)).linear_image tailL

theorem volume_frontier_lowerTail (hK : Convex ℝ K) (h : ℝ) :
    volume (frontier (lowerTail K h)) = 0 :=
  (convex_lowerTail hK h).addHaar_frontier volume

theorem volume_frontier_upperTail (hK : Convex ℝ K) (h : ℝ) :
    volume (frontier (upperTail K h)) = 0 :=
  (convex_upperTail hK h).addHaar_frontier volume

/-- `lem:bdry` (1), lower version. -/
theorem mem_frontier_lowerTail (hK : IsConvexBody K) {h : ℝ} (hh : botE K < h) {p : E^n}
    (hp : consE h p ∈ K) (hlt : ∀ b < h, consE b p ∉ K) : p ∈ frontier (lowerTail K h) := by
  have hmem : p ∈ lowerTail K h :=
    ⟨consE h p, ⟨hp, by simp only [mem_ofPred_eq, consE_apply_zero, le_refl]⟩, tailE_consE _ _⟩
  refine ⟨subset_closure hmem, fun hint => ?_⟩
  obtain ⟨q, hqK, hq0⟩ := hK.exists_botE
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  obtain ⟨v, hv⟩ : ∃ v, v = p - tailE q := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ / (2 * (‖v‖ + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hpv : p + ε • v ∈ lowerTail K h := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε0.le, hε]
    have h2 : 0 < 2 * (‖v‖ + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2]
    nlinarith [norm_nonneg v]
  obtain ⟨x, ⟨hxK, hx0⟩, hxt⟩ := hpv
  have hx0' : x 0 ≤ h := hx0
  have hc : (1 + ε) ≠ 0 := by positivity
  obtain ⟨y, hy⟩ : ∃ y : E^(n + 1), y = (1 / (1 + ε)) • x + (ε / (1 + ε)) • q := ⟨_, rfl⟩
  have hyK : y ∈ K := by
    rw [hy]
    exact hK.2.1 hxK hqK (by positivity) (by positivity) (by field_simp)
  have h1 : (1 + ε) • y = x + ε • q := by
    rw [hy, smul_add, smul_smul, smul_smul,
      show (1 + ε) * (1 / (1 + ε)) = 1 by field_simp,
      show (1 + ε) * (ε / (1 + ε)) = ε by field_simp, one_smul]
  have hyt : tailE y = p := by
    have h2 : (1 + ε) • tailE y = (1 + ε) • p := by
      rw [← tailE_smul, h1, tailE_add, tailE_smul, hxt, hv]
      module
    exact smul_right_injective _ hc h2
  have hy0 : y 0 < h := by
    have h1' := congrArg (fun z : E^(n + 1) => z 0) h1
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at h1'
    rw [hq0] at h1'
    have : (1 + ε) * y 0 < (1 + ε) * h := by rw [h1']; nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  apply hlt (y 0) hy0
  rw [← hyt, consE_tailE]
  exact hyK

/-- `lem:bdry` (1), upper version. -/
theorem mem_frontier_upperTail (hK : IsConvexBody K) {h : ℝ} (hh : h < topE K) {p : E^n}
    (hp : consE h p ∈ K) (hgt : ∀ b > h, consE b p ∉ K) : p ∈ frontier (upperTail K h) := by
  have hmem : p ∈ upperTail K h :=
    ⟨consE h p, ⟨hp, by simp only [mem_ofPred_eq, consE_apply_zero, le_refl]⟩, tailE_consE _ _⟩
  refine ⟨subset_closure hmem, fun hint => ?_⟩
  obtain ⟨q, hqK, hq0⟩ := hK.exists_topE
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  obtain ⟨v, hv⟩ : ∃ v, v = p - tailE q := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ / (2 * (‖v‖ + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hpv : p + ε • v ∈ upperTail K h := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε0.le, hε]
    have h2 : 0 < 2 * (‖v‖ + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2]
    nlinarith [norm_nonneg v]
  obtain ⟨x, ⟨hxK, hx0⟩, hxt⟩ := hpv
  have hx0' : h ≤ x 0 := hx0
  have hc : (1 + ε) ≠ 0 := by positivity
  obtain ⟨y, hy⟩ : ∃ y : E^(n + 1), y = (1 / (1 + ε)) • x + (ε / (1 + ε)) • q := ⟨_, rfl⟩
  have hyK : y ∈ K := by
    rw [hy]
    exact hK.2.1 hxK hqK (by positivity) (by positivity) (by field_simp)
  have h1 : (1 + ε) • y = x + ε • q := by
    rw [hy, smul_add, smul_smul, smul_smul,
      show (1 + ε) * (1 / (1 + ε)) = 1 by field_simp,
      show (1 + ε) * (ε / (1 + ε)) = ε by field_simp, one_smul]
  have hyt : tailE y = p := by
    have h2 : (1 + ε) • tailE y = (1 + ε) • p := by
      rw [← tailE_smul, h1, tailE_add, tailE_smul, hxt, hv]
      module
    exact smul_right_injective _ hc h2
  have hy0 : h < y 0 := by
    have h1' := congrArg (fun z : E^(n + 1) => z 0) h1
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at h1'
    rw [hq0] at h1'
    have : (1 + ε) * h < (1 + ε) * y 0 := by rw [h1']; nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  apply hgt (y 0) hy0
  rw [← hyt, consE_tailE]
  exact hyK

/-- `lem:bdry` (3): above an interior point of the bottom section, the vertical line enters the
interior of `K`. -/
theorem eventually_consE_mem_interior (hK : IsConvexBody K) {p : E^n}
    (hp : p ∈ interior (sec K (botE K))) : ∀ᶠ b in 𝓝[>] botE K, consE b p ∈ interior K := by
  obtain ⟨q, hq⟩ := hK.2.2
  have hq0 : botE K < q 0 := botE_lt_of_mem_interior hK hq
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  obtain ⟨w, hw⟩ : ∃ w, w = p - tailE q := ⟨_, rfl⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℝ, l₀ = min (1 / 2) (δ / (2 * (‖w‖ + 1))) := ⟨_, rfl⟩
  have hl₀pos : 0 < l₀ := by rw [hl₀]; exact lt_min (by norm_num) (by positivity)
  have hl₀half : l₀ ≤ 1 / 2 := by rw [hl₀]; exact min_le_left _ _
  have hl₀δ : l₀ ≤ δ / (2 * (‖w‖ + 1)) := by rw [hl₀]; exact min_le_right _ _
  have hd : 0 < q 0 - botE K := by linarith
  refine Filter.mem_of_superset
    (Ioo_mem_nhdsGT (show botE K < botE K + l₀ * (q 0 - botE K) by nlinarith)) ?_
  intro b hb
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (b - botE K) / (q 0 - botE K) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; exact div_pos (by linarith [hb.1]) hd
  have hlaml : lam < l₀ := by
    rw [hlam, div_lt_iff₀ hd]; linarith [hb.2]
  have hlam1 : lam < 1 := by linarith
  have hne : (1 - lam) ≠ 0 := by linarith
  obtain ⟨p'', hp''⟩ : ∃ p'' : E^n, p'' = (1 - lam)⁻¹ • (p - lam • tailE q) := ⟨_, rfl⟩
  have hp''mem : p'' ∈ sec K (botE K) := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have e : p'' - p = ((1 - lam)⁻¹ * lam) • w := by
      rw [hp'', hw]
      match_scalars <;> (field_simp; try ring)
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hinv : (1 - lam)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h3 := (le_div_iff₀ (by positivity)).1 hl₀δ
    calc (1 - lam)⁻¹ * lam * ‖w‖ ≤ 2 * lam * ‖w‖ := by gcongr
      _ < 2 * l₀ * (‖w‖ + 1) := by nlinarith [norm_nonneg w]
      _ ≤ δ := by linarith [h3, show 2 * l₀ * (‖w‖ + 1) = l₀ * (2 * (‖w‖ + 1)) by ring]
  have hcomb : consE b p = (1 - lam) • consE (botE K) p'' + lam • q := by
    refine ext_consE ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, consE_apply_zero, smul_eq_mul]
      rw [hlam]
      field_simp
      ring
    · rw [tailE_add, tailE_smul, tailE_smul, tailE_consE, tailE_consE, hp'', smul_smul,
        mul_inv_cancel₀ hne, one_smul, sub_add_cancel]
  show consE b p ∈ interior K
  rw [hcomb]
  exact hK.2.1.combo_closure_interior_mem_interior (subset_closure hp''mem) hq (by linarith)
    hlam0 (by ring)

end RieszBases
