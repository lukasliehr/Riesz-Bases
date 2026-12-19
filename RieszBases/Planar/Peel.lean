module

public import RieszBases.Planar.DLGeom

@[expose] public section

/-!
# Peeling a centrally symmetric polygon

Let `V ⊆ ℝ²` be finite with `V = -V`, consisting of extreme points of `P = conv V`, and let `P`
have nonempty interior. We find an edge `[a, b]` of `P` (`exists_edge`), show that every vertex `x`
has `x - u ∈ P` or `x + u ∈ P` for `u = b - a` (`chord`), and peel the pair of edges parallel to
`u` off `P`: `P = conv V' + [-u/2, u/2]` with `|V'| < |V|` and `V' = -V'` (`exists_peel`).
-/

open Set Finset
open scoped Pointwise

namespace RieszBases

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The linear functional `z ↦ w₀ z₀ + w₁ z₁`. -/
def lf (w₀ w₁ : ℝ) (z : E2) : ℝ := w₀ * z 0 + w₁ * z 1

theorem lf_add (w₀ w₁ : ℝ) (x y : E2) : lf w₀ w₁ (x + y) = lf w₀ w₁ x + lf w₀ w₁ y := by
  simp [lf]; ring

theorem lf_sub (w₀ w₁ : ℝ) (x y : E2) : lf w₀ w₁ (x - y) = lf w₀ w₁ x - lf w₀ w₁ y := by
  simp [lf]; ring

theorem lf_neg (w₀ w₁ : ℝ) (x : E2) : lf w₀ w₁ (-x) = -lf w₀ w₁ x := by
  simp [lf]; ring

theorem lf_smul (w₀ w₁ : ℝ) (t : ℝ) (x : E2) : lf w₀ w₁ (t • x) = t * lf w₀ w₁ x := by
  simp [lf]; ring

theorem ne_zero_coord {u : E2} (hu : u ≠ 0) : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
  by_contra h
  push Not at h
  exact hu (ext2 (by simp [h.1]) (by simp [h.2]))

/-- In the plane, the kernel of a nonzero linear functional is spanned by any nonzero vector in
it. -/
theorem exists_smul_of_lf_eq_zero {w₀ w₁ : ℝ} (hw : w₀ ≠ 0 ∨ w₁ ≠ 0) {u y : E2} (hu : u ≠ 0)
    (hfu : lf w₀ w₁ u = 0) (hfy : lf w₀ w₁ y = 0) : ∃ s : ℝ, y = s • u := by
  unfold lf at hfu hfy
  have hdet : y 0 * u 1 - y 1 * u 0 = 0 := by
    rcases hw with hw | hw
    · have : w₀ * (y 0 * u 1 - y 1 * u 0) = 0 := by linear_combination u 1 * hfy - y 1 * hfu
      exact (mul_eq_zero.1 this).resolve_left hw
    · have : w₁ * (y 0 * u 1 - y 1 * u 0) = 0 := by linear_combination -(u 0 * hfy) + y 0 * hfu
      exact (mul_eq_zero.1 this).resolve_left hw
  rcases ne_zero_coord hu with hu0 | hu1
  · refine ⟨y 0 / u 0, ext2 ?_ ?_⟩
    · simp [hu0]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp
      linarith
  · refine ⟨y 1 / u 1, ext2 ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp
      linarith
    · simp [hu1]

/-! ### An edge -/

/-- A finite set with two distinct points has an "edge": two distinct points minimizing a
nonzero linear functional. -/
theorem exists_edge (V : Finset E2) (hV : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) :
    ∃ w₀ w₁ : ℝ, (w₀ ≠ 0 ∨ w₁ ≠ 0) ∧ ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧
      lf w₀ w₁ a = lf w₀ w₁ b ∧ ∀ v ∈ V, lf w₀ w₁ a ≤ lf w₀ w₁ v := by
  classical
  obtain ⟨x, hx, -⟩ := id hV
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image V (fun v : E2 => v 0) ⟨x, hx⟩
  by_cases hcase : ∃ b ∈ V, b ≠ a ∧ b 0 = a 0
  · obtain ⟨b, hb, hba, hb0⟩ := hcase
    refine ⟨1, 0, Or.inl one_ne_zero, a, ha, b, hb, hba.symm, ?_, fun v hv => ?_⟩
    · simp [lf, hb0]
    · simpa [lf] using hamin v hv
  · push Not at hcase
    have hgt : ∀ v ∈ V.erase a, a 0 < v 0 := by
      intro v hv
      rw [Finset.mem_erase] at hv
      exact lt_of_le_of_ne (hamin v hv.2) (Ne.symm (hcase v hv.2 hv.1))
    have hne : (V.erase a).Nonempty := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hV
      by_cases hxa : x = a
      · exact ⟨y, Finset.mem_erase.2 ⟨fun h => hxy (hxa.trans h.symm), hy⟩⟩
      · exact ⟨x, Finset.mem_erase.2 ⟨hxa, hx⟩⟩
    set σ : E2 → ℝ := fun v => (v 1 - a 1) / (v 0 - a 0) with hσ
    obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (V.erase a) σ hne
    have hb' := Finset.mem_erase.1 hb
    have hkey : ∀ v ∈ V.erase a, lf (-σ b) 1 v - lf (-σ b) 1 a = (v 0 - a 0) * (σ v - σ b) := by
      intro v hv
      have hpos : v 0 - a 0 ≠ 0 := (sub_pos.2 (hgt v hv)).ne'
      simp only [lf, hσ]
      field_simp
      ring
    refine ⟨-σ b, 1, Or.inr one_ne_zero, a, ha, b, hb'.2, Ne.symm hb'.1, ?_, fun v hv => ?_⟩
    · have := hkey b hb
      simp only [sub_self, mul_zero] at this
      linarith
    · by_cases hva : v = a
      · rw [hva]
      · have hv' : v ∈ V.erase a := Finset.mem_erase.2 ⟨hva, hv⟩
        have := hkey v hv'
        have h1 : 0 < v 0 - a 0 := sub_pos.2 (hgt v hv')
        have h2 : 0 ≤ σ v - σ b := sub_nonneg.2 (hbmin v hv')
        nlinarith

/-! ### The chord lemma -/

/-- **Every vertex has a chord of length `|u|` in direction `u`** (Lemma `lem:peel`, step (3)). -/
theorem chord {P : Set E2} (hcv : Convex ℝ P) (hsymP : ∀ z ∈ P, -z ∈ P) {w₀ w₁ : ℝ}
    (hw : w₀ ≠ 0 ∨ w₁ ≠ 0) {a b : E2} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b)
    (hfab : lf w₀ w₁ a = lf w₀ w₁ b) (hmin : ∀ z ∈ P, lf w₀ w₁ a ≤ lf w₀ w₁ z) {x : E2}
    (hx : x ∈ P.extremePoints ℝ) : x - (b - a) ∈ P ∨ x + (b - a) ∈ P := by
  have hu0 : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hxP : x ∈ P := hx.1
  have hfu : lf w₀ w₁ (b - a) = 0 := by rw [lf_sub, ← hfab, sub_self]
  have hfx1 : lf w₀ w₁ a ≤ lf w₀ w₁ x := hmin x hxP
  have hfx2 : lf w₀ w₁ x ≤ -lf w₀ w₁ a := by
    have := hmin (-x) (hsymP x hxP)
    rw [lf_neg] at this
    linarith
  -- the parameter `t`
  set m := lf w₀ w₁ a with hm
  set t : ℝ := if m < 0 then (lf w₀ w₁ x - m) / (-2 * m) else 0 with ht
  have ht0 : 0 ≤ t := by
    rw [ht]; split_ifs with h
    · exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl
  have ht1 : t ≤ 1 := by
    rw [ht]; split_ifs with h
    · rw [div_le_one (by linarith)]; linarith
    · norm_num
  set y : E2 := (1 - t) • a + t • (-b) with hy
  set y' : E2 := (1 - t) • b + t • (-a) with hy'
  have hyP : y ∈ P := hcv ha (hsymP b hb) (by linarith) ht0 (by ring)
  have hy'P : y' ∈ P := hcv hb (hsymP a ha) (by linarith) ht0 (by ring)
  have hyy' : y' = y + (b - a) := by
    rw [hy', hy]; module
  have hfy : lf w₀ w₁ y = lf w₀ w₁ x := by
    have h1 : lf w₀ w₁ y = (1 - t) * m - t * lf w₀ w₁ b := by
      rw [hy, lf_add, lf_smul, lf_smul, lf_neg]; ring
    rw [h1, ← hfab, ht]
    split_ifs with h
    · have hm0 : m ≠ 0 := h.ne
      field_simp
      ring
    · have hm0 : m = 0 := by push Not at h; linarith
      have hfx0 : lf w₀ w₁ x = 0 := by linarith
      rw [hm0, hfx0]; ring
  obtain ⟨s, hs⟩ := exists_smul_of_lf_eq_zero hw hu0 hfu (show lf w₀ w₁ (x - y) = 0 by
    rw [lf_sub, hfy, sub_self])
  have hxys : x = y + s • (b - a) := by rw [← hs]; abel
  rcases le_or_gt 1 s with hs1 | hs1
  · -- `s ≥ 1`: `x - u` lies between `y` and `x`
    left
    have hs0 : 0 < s := by linarith
    have hmem := hcv hxP hyP (show 0 ≤ 1 - 1 / s by rw [sub_nonneg, div_le_one hs0]; exact hs1)
      (show (0 : ℝ) ≤ 1 / s by positivity) (by ring)
    convert hmem using 1
    rw [hxys]
    apply ext2 <;> simp <;> field_simp <;> ring
  rcases le_or_gt s 0 with hs0 | hs0
  · -- `s ≤ 0`: `x + u` lies between `x` and `y'`
    right
    have hpos : 0 < 1 - s := by linarith
    have hmem := hcv hxP hy'P (show 0 ≤ 1 - 1 / (1 - s) by
        rw [sub_nonneg, div_le_one hpos]; linarith)
      (show (0 : ℝ) ≤ 1 / (1 - s) by positivity) (by ring)
    convert hmem using 1
    rw [hyy', hxys]
    apply ext2 <;> simp <;> field_simp <;> ring
  · -- `0 < s < 1` contradicts extremality
    exfalso
    have hopen : x ∈ openSegment ℝ y y' := by
      refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
      rw [hyy', hxys]
      module
    have hyx : y = x := hx.2 hyP hy'P hopen
    rw [hxys, left_eq_add, smul_eq_zero] at hyx
    rcases hyx with h | h
    · exact hs0.ne' h
    · exact hu0 h

/-! ### Extreme points of polytopes -/

theorem convexHull_extremePoints_finset (V : Finset E2) :
    convexHull ℝ ((convexHull ℝ (V : Set E2)).extremePoints ℝ) = convexHull ℝ (V : Set E2) := by
  have hc : IsCompact (convexHull ℝ (V : Set E2)) :=
    V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hfin : ((convexHull ℝ (V : Set E2)).extremePoints ℝ).Finite :=
    V.finite_toSet.subset extremePoints_convexHull_subset
  have h := closure_convexHull_extremePoints hc (convex_convexHull ℝ _)
  rwa [(hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at h

theorem neg_mem_extremePoints {P : Set E2} (hsymP : ∀ z ∈ P, -z ∈ P) {x : E2}
    (hx : x ∈ P.extremePoints ℝ) : -x ∈ P.extremePoints ℝ := by
  refine ⟨hsymP x hx.1, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
  have hseg' : x ∈ openSegment ℝ (-y₁) (-y₂) := by
    obtain ⟨p, q, hp, hq, hpq, hpqx⟩ := hseg
    refine ⟨p, q, hp, hq, hpq, ?_⟩
    rw [smul_neg, smul_neg, ← neg_add, hpqx, neg_neg]
  have := hx.2 (hsymP y₁ hy₁) (hsymP y₂ hy₂) hseg'
  rw [← this, neg_neg]

theorem convexHull_symm {V : Finset E2} (hsym : ∀ v ∈ V, -v ∈ V) :
    ∀ z ∈ convexHull ℝ (V : Set E2), -z ∈ convexHull ℝ (V : Set E2) := by
  intro z hz
  have h1 : -(V : Set E2) ⊆ (V : Set E2) := fun v hv => by
    simpa using hsym (-v) (by simpa using hv)
  have h2 : -z ∈ -convexHull ℝ (V : Set E2) := by simpa using hz
  rw [← convexHull_neg] at h2
  exact convexHull_mono h1 h2

/-! ### Peeling -/

theorem mem_segment_half_iff (u s : E2) :
    s ∈ segment ℝ (-((1 / 2 : ℝ) • u)) ((1 / 2 : ℝ) • u) ↔
      ∃ t : ℝ, |t| ≤ 1 / 2 ∧ s = t • u := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    refine ⟨(q - p) / 2, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [smul_neg, smul_smul, smul_smul, ← sub_eq_neg_add, ← sub_smul]
      congr 1; ring
  · rintro ⟨t, ht, rfl⟩
    rw [abs_le] at ht
    refine ⟨1 / 2 - t, 1 / 2 + t, by linarith, by linarith, by ring, ?_⟩
    rw [smul_neg, smul_smul, smul_smul, ← sub_eq_neg_add, ← sub_smul]
    congr 1; ring

theorem convex_lf_ge (w₀ w₁ c : ℝ) : Convex ℝ {z : E2 | c ≤ lf w₀ w₁ z} := by
  intro x hx y hy p q hp hq hpq
  simp only [Set.mem_ofPred_eq, lf_add, lf_smul] at hx hy ⊢
  have hc : p * c + q * c = c := by rw [← add_mul, hpq, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_left hy hq]

/-- **Peeling** (Lemma `lem:peel`). -/
theorem exists_peel (V : Finset E2) (hsym : ∀ v ∈ V, -v ∈ V)
    (hext : ∀ v ∈ V, v ∈ (convexHull ℝ (V : Set E2)).extremePoints ℝ)
    (hint : (interior (convexHull ℝ (V : Set E2))).Nonempty) :
    ∃ (u : E2) (V' : Finset E2), u ≠ 0 ∧ V'.card < V.card ∧ (∀ v ∈ V', -v ∈ V') ∧
      convexHull ℝ (V : Set E2) =
        convexHull ℝ (V' : Set E2) + segment ℝ (-((1 / 2 : ℝ) • u)) ((1 / 2 : ℝ) • u) := by
  classical
  set P := convexHull ℝ (V : Set E2) with hP
  have hcv : Convex ℝ P := convex_convexHull ℝ _
  have hsymP := convexHull_symm hsym
  -- two distinct points of `V`
  have hV2 : ∃ x ∈ V, ∃ y ∈ V, x ≠ y := by
    by_contra h
    push Not at h
    obtain ⟨z, hz⟩ := hint
    have hzP : z ∈ P := interior_subset hz
    have hVne : (V : Set E2).Nonempty := by
      by_contra hV
      rw [Set.not_nonempty_iff_eq_empty] at hV
      rw [hP, hV, convexHull_empty] at hzP
      exact hzP
    obtain ⟨v₀, hv₀⟩ := hVne
    have hsub : P ⊆ {v₀} :=
      convexHull_min (fun v hv => Set.mem_singleton_iff.2 (h v hv v₀ hv₀)) (convex_singleton v₀)
    have := interior_mono hsub hz
    rw [interior_singleton] at this
    exact this
  -- an edge `[a, b]`
  obtain ⟨w₀, w₁, hw, a, ha, b, hb, hab, hfab, hmin⟩ := exists_edge V hV2
  have haP : a ∈ P := subset_convexHull ℝ _ ha
  have hbP : b ∈ P := subset_convexHull ℝ _ hb
  set u := b - a with hu
  have hu0 : u ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hminP : ∀ z ∈ P, lf w₀ w₁ a ≤ lf w₀ w₁ z := fun z hz =>
    (convexHull_min (fun v hv => hmin v hv) (convex_lf_ge w₀ w₁ (lf w₀ w₁ a)) hz :
      z ∈ {z : E2 | lf w₀ w₁ a ≤ lf w₀ w₁ z})
  have hchord : ∀ x ∈ V, x - u ∈ P ∨ x + u ∈ P := fun x hx =>
    chord hcv hsymP hw haP hbP hab hfab hminP (hext x hx)
  have hnotboth : ∀ x ∈ V, x - u ∈ P → x + u ∉ P := by
    intro x hx h1 h2
    have hopen : x ∈ openSegment ℝ (x - u) (x + u) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have := (hext x hx).2 h1 h2 hopen
    rw [sub_eq_self] at this
    exact hu0 this
  -- the peeled vertices
  set φ : E2 → E2 := fun x => if x - u ∈ P then x - (1 / 2 : ℝ) • u else x + (1 / 2 : ℝ) • u
    with hφ
  have hφ1 : ∀ x, x - u ∈ P → φ x = x - (1 / 2 : ℝ) • u := fun x h => by simp [hφ, h]
  have hφ2 : ∀ x, x - u ∉ P → φ x = x + (1 / 2 : ℝ) • u := fun x h => by simp [hφ, h]
  set V' := V.image φ with hV'
  refine ⟨u, V', hu0, ?_, ?_, ?_⟩
  · -- counting
    have ha' : a - u ∉ P := by
      intro hau
      have hopen : a ∈ openSegment ℝ (a - u) b :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hu]; module⟩
      have := (hext a ha).2 hau hbP hopen
      exact hu0 (sub_eq_self.1 this)
    have hbu : b - u ∈ P := by rw [hu, sub_sub_cancel]; exact haP
    have hφab : φ b = φ a := by
      rw [hφ1 b hbu, hφ2 a ha', hu]; module
    have hsub : V' = (V.erase a).image φ := by
      ext z
      simp only [hV', Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxa : x = a
        · exact ⟨b, ⟨Ne.symm hab, hb⟩, by rw [hφab, hxa]⟩
        · exact ⟨x, ⟨hxa, hx⟩, rfl⟩
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [hsub]
    calc ((V.erase a).image φ).card ≤ (V.erase a).card := Finset.card_image_le
      _ < V.card := Finset.card_erase_lt_of_mem ha
  · -- symmetry
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    refine Finset.mem_image.2 ⟨-x, hsym x hx, ?_⟩
    by_cases h1 : x - u ∈ P
    · have h2 : -x + u ∈ P := by
        have := hsymP _ h1
        rwa [neg_sub, sub_eq_neg_add] at this
      have h3 : -x - u ∉ P := fun h3 => hnotboth (-x) (hsym x hx) h3 h2
      rw [hφ2 _ h3, hφ1 _ h1]
      module
    · have h2 : x + u ∈ P := (hchord x hx).resolve_left h1
      have h3 : -x - u ∈ P := by
        have := hsymP _ h2
        rwa [neg_add, ← sub_eq_add_neg] at this
      rw [hφ1 _ h3, hφ2 _ h1]
      module
  · -- the hull identity
    have hpair : ∀ x ∈ V, φ x - (1 / 2 : ℝ) • u ∈ P ∧ φ x + (1 / 2 : ℝ) • u ∈ P := by
      intro x hx
      have hxP : x ∈ P := subset_convexHull ℝ _ hx
      by_cases h1 : x - u ∈ P
      · rw [hφ1 x h1]
        constructor
        · convert h1 using 1; module
        · convert hxP using 1; module
      · have h2 : x + u ∈ P := (hchord x hx).resolve_left h1
        rw [hφ2 x h1]
        constructor
        · convert hxP using 1; module
        · convert h2 using 1; module
    rw [← convexHull_pair, ← convexHull_add]
    apply le_antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro x hx
      apply subset_convexHull
      rw [Set.mem_add]
      by_cases h1 : x - u ∈ P
      · refine ⟨φ x, Finset.mem_coe.2 (Finset.mem_image_of_mem φ hx), (1 / 2 : ℝ) • u,
          Set.mem_insert_of_mem _ rfl, ?_⟩
        rw [hφ1 x h1]; module
      · refine ⟨φ x, Finset.mem_coe.2 (Finset.mem_image_of_mem φ hx), -((1 / 2 : ℝ) • u),
          Set.mem_insert _ _, ?_⟩
        rw [hφ2 x h1]; module
    · apply convexHull_min _ hcv
      intro w hw
      rw [Set.mem_add] at hw
      obtain ⟨z, hz, t, ht, rfl⟩ := hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      rcases ht with rfl | ht
      · rw [← sub_eq_add_neg]; exact (hpair x hx).1
      · rw [Set.mem_singleton_iff.1 ht]; exact (hpair x hx).2

end RieszBases
