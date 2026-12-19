module

public import Solution
public import RieszBases

@[expose] public section

/-!
# Examples and checks of the public definitions

We compare the Riesz bounds with the formulation using finitely supported
coefficients. The geometric examples include an edge of a square, the
facets of an interval and a triangular facet of a tetrahedron.
-/

open MeasureTheory Set Submodule
open scoped InnerProductSpace

local notation "ℝ^" d => EuclideanSpace ℝ (Fin d)
local notation "L²(" K ")" => Lp ℂ 2 (volume.restrict K)

namespace ShowcaseChecks

/-! ## Agreement with the definitions used in the proof -/

section

variable {d : ℕ} (K Λ P F : Set (ℝ^d))

example : IsRieszBasisOfExponentials K Λ ↔ RieszBases.IsRieszBasisOfExponentials K Λ :=
  Iff.rfl

example : AdmitsRieszBasisOfExponentials K ↔ RieszBases.AdmitsRieszBasisOfExponentials K :=
  Iff.rfl

example : IsPolytope P ↔ RieszBases.IsPolytope P := Iff.rfl

example : IsCentrallySymmetric P ↔ RieszBases.IsCentrallySymmetric P := Iff.rfl

example : IsFacet P F ↔ RieszBases.IsFacet P F := Iff.rfl

example : HasCentrallySymmetricFacets P ↔
    ∀ F, RieszBases.IsFacet P F → RieszBases.IsCentrallySymmetric F := Iff.rfl

end

/-! ## Finitely supported coefficients -/

/-- The two inequalities in the showcase are precisely the estimates on all
finitely supported coefficient families. Thus zeros inside a finite sum
make no difference to the choice of bounds. -/
theorem rieszBounds_iff_finsupp {d : ℕ} {K : Set (ℝ^d)} {ι : Type*} (E : ι → L²(K)) :
    HasRieszBounds E ↔
      ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧
        ∀ c : ι →₀ ℂ,
          α * ∑ i ∈ c.support, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ c.support, c i • E i‖ ^ 2 ∧
          ‖∑ i ∈ c.support, c i • E i‖ ^ 2 ≤ β * ∑ i ∈ c.support, ‖c i‖ ^ 2 := by
  classical
  constructor
  · rintro ⟨α, β, hα, hβ, hb⟩
    exact ⟨α, β, hα, hβ, fun c => hb c.support c⟩
  rintro ⟨α, β, hα, hβ, hb⟩
  refine ⟨α, β, hα, hβ, fun S c => ?_⟩
  let f := Finsupp.indicator S (fun i _ => c i)
  have hs : f.support ⊆ S := Finsupp.support_indicator_subset S _
  have hf (i) (hi : i ∈ S) : f i = c i := Finsupp.indicator_of_mem hi _
  have hor (i) (hi : i ∈ S) (hn : i ∉ f.support) : c i = 0 := by
    rw [← hf i hi, ← Finsupp.notMem_support_iff]
    exact hn
  have hc : ∑ i ∈ f.support, ‖f i‖ ^ 2 = ∑ i ∈ S, ‖c i‖ ^ 2 := by
    refine (Finset.sum_congr rfl fun i hi => by rw [hf i (hs hi)]).trans ?_
    exact Finset.sum_subset hs (fun i hi hn => by simp [hor i hi hn])
  have he : ∑ i ∈ f.support, f i • E i = ∑ i ∈ S, c i • E i := by
    refine (Finset.sum_congr rfl fun i hi => by rw [hf i (hs hi)]).trans ?_
    exact Finset.sum_subset hs (fun i hi hn => by simp [hor i hi hn])
  rw [← hc, ← he]
  exact hb f

-- `exp` is `Complex.exp`, `π` is `Real.pi`, `I` is `Complex.I`, inner is the real inner product.
example {d : ℕ} (ξ x : EuclideanSpace ℝ (Fin d)) :
    e ξ x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ ξ x : ℝ) : ℂ)) := rfl

-- The real inner product on `EuclideanSpace ℝ (Fin d)` is the dot product.
example {d : ℕ} (ξ x : EuclideanSpace ℝ (Fin d)) : (inner ℝ ξ x : ℝ) = ∑ i, ξ i * x i := by
  simp [PiLp.inner_apply, mul_comm]

-- `volume` on `EuclideanSpace` is Lebesgue measure transported from `Fin d → ℝ`.
example (d : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → ℝ^d) volume volume :=
  PiLp.volume_preserving_toLp (Fin d)

-- The `•` in `IsCentrallySymmetric` is ordinary scalar multiplication by 2 (c + c).
example {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsCentrallySymmetric A ↔ ∃ c : EuclideanSpace ℝ (Fin d), ∀ x ∈ A, (c + c) - x ∈ A := by
  simp [IsCentrallySymmetric, two_smul]

-- A full-dimensional convex set is never a facet of itself (d - 1 ≠ d for d ≥ 1).
example (d : ℕ) (hd : 1 ≤ d) (P : Set (EuclideanSpace ℝ (Fin d))) (hP : Convex ℝ P)
    (hint : (interior P).Nonempty) : ¬ IsFacet P P := by
  rintro ⟨-, -, h⟩
  rw [affineDimension, hP.interior_nonempty_iff_affineSpan_eq_top.1 hint, AffineSubspace.direction_top,
    finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h
  omega

-- The empty set is never a facet.
example {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : ¬ IsFacet P ∅ := by
  rintro ⟨h, -, -⟩; exact Set.not_nonempty_empty h

-- A convex set of positive measure has nonempty interior (so its closure is full-dimensional).
example (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (hK : Convex ℝ K) (hK₀ : 0 < volume K) :
    (interior K).Nonempty := by
  by_contra h
  rw [hK.interior_nonempty_iff_affineSpan_eq_top] at h
  have := Measure.addHaar_affineSubspace (volume : Measure (EuclideanSpace ℝ (Fin d))) _ h
  exact (measure_mono_null (subset_affineSpan ℝ K) this ▸ hK₀).false

/-! ## The empty frequency set -/

theorem not_rb_empty {d : ℕ} (K : Set (ℝ^d)) (hK : 0 < volume K) :
    ¬ IsRieszBasisOfExponentials K ∅ := by
  rintro ⟨-, E, -, hD, -⟩
  have hrange : {x | ∃ ξ, E ξ = x} = (∅ : Set L²(K)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro ⟨ξ, hξ⟩
    exact hξ.elim
  rw [IsCompleteSystem, hrange, Submodule.span_empty, Submodule.bot_coe] at hD
  have hall : ∀ f : L²(K), f = 0 := by
    intro f
    have h1 := hD.closure_eq
    rw [closure_singleton] at h1
    have : f ∈ ({0} : Set L²(K)) := h1 ▸ Set.mem_univ f
    exact this
  have hex : ∃ n : ℕ, volume.restrict K (Metric.closedBall (0 : ℝ^d) n) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : volume.restrict K (⋃ n : ℕ, Metric.closedBall (0 : ℝ^d) n) = 0 :=
      measure_iUnion_null hcon
    rw [Metric.iUnion_closedBall_nat, Measure.restrict_apply_univ] at this
    exact hK.ne' this
  obtain ⟨n, hn⟩ := hex
  have hfin : volume.restrict K (Metric.closedBall (0 : ℝ^d) n) ≠ ⊤ :=
    (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_closedBall_lt_top).ne
  have hnorm := norm_indicatorConstLp (μ := volume.restrict K) (c := (1 : ℂ))
    (hs := Metric.isClosed_closedBall.measurableSet) (hμs := hfin) (p := 2) two_ne_zero
    ENNReal.ofNat_ne_top
  have hpos : 0 < (volume.restrict K).real (Metric.closedBall (0 : ℝ^d) n) := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hn hfin
  have : (0 : ℝ) < ‖(1 : ℂ)‖ * (volume.restrict K).real (Metric.closedBall (0 : ℝ^d) n) ^
      (1 / (2 : ENNReal).toReal) := by
    rw [norm_one, one_mul]; exact Real.rpow_pos_of_pos hpos _
  rw [← hnorm, hall (indicatorConstLp _ _ _ _), norm_zero] at this
  exact lt_irrefl _ this

/-! ## The measure of a set admitting a basis -/

theorem norm_e {d : ℕ} (ξ x : ℝ^d) : ‖e ξ x‖ = 1 := by
  have : (2 * (Real.pi : ℂ) * Complex.I * ((⟪ξ, x⟫_ℝ : ℝ) : ℂ)) = ((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  simp only [e]
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem rb_finite {d : ℕ} (K Λ : Set (ℝ^d)) (hΛ : Λ.Nonempty)
    (h : IsRieszBasisOfExponentials K Λ) : volume K < ⊤ := by
  obtain ⟨-, E, hE, -⟩ := h
  obtain ⟨ξ, hξ⟩ := hΛ
  have h1 : MemLp (e ξ) 2 (volume.restrict K) := (Lp.memLp (E ⟨ξ, hξ⟩)).ae_eq (hE ⟨ξ, hξ⟩)
  have h2 : MemLp (fun _ : ℝ^d => (1 : ℝ)) 2 (volume.restrict K) := by
    convert h1.norm using 1
    funext x
    exact (norm_e ξ x).symm
  rw [memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top] at h2
  rcases h2 with h2 | h2
  · exact absurd h2 one_ne_zero
  · simpa using h2

/-! ## Sets of infinite measure -/

theorem not_admits_of_infinite {d : ℕ} (K : Set (ℝ^d)) (hK : volume K = ⊤) :
    ¬ AdmitsRieszBasisOfExponentials K := by
  rintro ⟨Λ, hΛ⟩
  rcases Λ.eq_empty_or_nonempty with h | h
  · subst h
    exact not_rb_empty K (by rw [hK]; exact ENNReal.zero_lt_top) hΛ
  · exact (rb_finite K Λ h hΛ).ne hK

theorem polytope_finite {d : ℕ} (P : Set (ℝ^d)) (hP : IsPolytope P) : volume P < ⊤ := by
  obtain ⟨V, rfl⟩ := hP
  have hc : IsCompact (convexHull ℝ (V : Set (ℝ^d))) := V.finite_toSet.isCompact_convexHull ℝ
  exact hc.measure_lt_top

theorem infinite_case_consistent {d : ℕ} (K : Set (ℝ^d)) (hK : volume K = ⊤) :
    ¬ AdmitsRieszBasisOfExponentials K ∧ ¬ IsPolytope (closure K) := by
  refine ⟨not_admits_of_infinite K hK, fun hP => ?_⟩
  have := lt_of_le_of_lt (measure_mono subset_closure) (polytope_finite _ hP)
  rw [hK] at this
  exact lt_irrefl _ this

/-! ## An edge of the square -/

theorem square_edge_isFacet :
    IsFacet (d := 2) {x : ℝ^2 | ∀ i, |x i| ≤ 1} {x : ℝ^2 | (∀ i, |x i| ≤ 1) ∧ x 0 = 1} := by
  have hp : (EuclideanSpace.single 0 1 : ℝ^2) ∈ {x : ℝ^2 | (∀ i, |x i| ≤ 1) ∧ x 0 = 1} := by
    refine ⟨fun i => ?_, by simp⟩
    fin_cases i <;> simp
  have hq : (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 : ℝ^2) ∈
      {x : ℝ^2 | (∀ i, |x i| ≤ 1) ∧ x 0 = 1} := by
    refine ⟨fun i => ?_, by simp⟩
    fin_cases i <;> simp
  refine ⟨⟨_, hp⟩, fun _ => ⟨EuclideanSpace.proj 0, ?_⟩, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, EuclideanSpace.coe_proj]
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨hx, fun y hy => hx0 ▸ (abs_le.1 (hy 0)).2⟩
    · rintro ⟨hx, hmax⟩
      refine ⟨hx, le_antisymm (abs_le.1 (hx 0)).2 ?_⟩
      have := hmax (EuclideanSpace.single 0 1) hp.1
      simpa using this
  · rw [affineDimension, direction_affineSpan]
    have hle : vectorSpan ℝ {x : ℝ^2 | (∀ i, |x i| ≤ 1) ∧ x 0 = 1} ≤
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, y, hy, rfl⟩
      simp [hx.2, hy.2]
    set S := vectorSpan ℝ {x : ℝ^2 | (∀ i, |x i| ≤ 1) ∧ x 0 = 1}
    have hne_top : S ≠ ⊤ := by
      intro htop
      have : (EuclideanSpace.single 0 1 : ℝ^2) ∈ S := htop ▸ Submodule.mem_top
      have := hle this
      simp at this
    have hne_bot : S ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨_, vsub_mem_vectorSpan ℝ hq hp, ?_⟩
      intro h0
      have := congrArg (fun v : ℝ^2 => v 1) h0
      simp at this
    have h1 : 1 ≤ Module.finrank ℝ S := Submodule.one_le_finrank_iff.2 hne_bot
    have h2 := Submodule.finrank_lt hne_top
    rw [finrank_euclideanSpace_fin] at h2
    omega

/-! ## Symmetry of a segment -/

theorem segment_cs {d : ℕ} (a b : ℝ^d) : IsCentrallySymmetric (segment ℝ a b) := by
  refine ⟨(1 / 2 : ℝ) • (a + b), fun x hx => ?_⟩
  rw [segment_eq_image_lineMap] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  simp only [AffineMap.lineMap_apply_module, two_smul]
  module

-- The three points 0, 1 and 3 have no common center of symmetry.
theorem not_cs_example :
    ¬ IsCentrallySymmetric ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 3} : Set (ℝ^1)) := by
  rintro ⟨c, hc⟩
  have h0 := hc 0 (by simp)
  have h1 := hc (EuclideanSpace.single 0 1) (by simp)
  have h3 := hc (EuclideanSpace.single 0 3) (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h3
  have key : ∀ v w : ℝ^1, v = w → v 0 = w 0 := fun v w h => h ▸ rfl
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h3 with h3 | h3 | h3 <;>
    · have a := key _ _ h0; have b := key _ _ h1; have c' := key _ _ h3
      simp at a b c'
      linarith


/-! ## Facets in dimension one -/

theorem facet_d1_cs (P F : Set (ℝ^1)) (h : IsFacet P F) : IsCentrallySymmetric F := by
  obtain ⟨⟨x, hx⟩, -, hdim⟩ := h
  unfold affineDimension at hdim
  have hdim' : Module.finrank ℝ (vectorSpan ℝ F) = 0 := by rw [← direction_affineSpan, hdim]
  have hbot : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.1 hdim'
  rw [vectorSpan_eq_bot_iff_subsingleton] at hbot
  refine ⟨x, fun y hy => ?_⟩
  have := hbot hy hx
  subst this
  rw [two_smul, add_sub_cancel_right]; exact hy

theorem segment_rhs (a b : ℝ^1) :
    IsPolytope (segment ℝ a b) ∧ IsCentrallySymmetric (segment ℝ a b) ∧
      HasCentrallySymmetricFacets (segment ℝ a b) := by
  classical
  refine ⟨⟨{a, b}, ?_⟩, segment_cs a b, fun F hF => facet_d1_cs _ F hF⟩
  rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]

/-! ## A triangular facet in dimension three -/

def P3 : Set (ℝ^3) := {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 ≤ 1}
def F3 : Set (ℝ^3) := {x | x ∈ P3 ∧ x 2 = 0}

theorem F3_isFacet : IsFacet P3 F3 := by
  have h0 : (0 : ℝ^3) ∈ F3 := by
    refine ⟨⟨fun i => by simp, by simp⟩, by simp⟩
  have h1 : (EuclideanSpace.single 0 1 : ℝ^3) ∈ F3 := by
    refine ⟨⟨fun i => ?_, by simp⟩, by simp⟩
    fin_cases i <;> simp
  have h2 : (EuclideanSpace.single 1 1 : ℝ^3) ∈ F3 := by
    refine ⟨⟨fun i => ?_, by simp⟩, by simp⟩
    fin_cases i <;> simp
  refine ⟨⟨0, h0⟩, fun _ => ⟨-EuclideanSpace.proj 2, ?_⟩, ?_⟩
  · ext x
    simp only [F3, Set.mem_ofPred_eq, neg_apply, EuclideanSpace.coe_proj,
      neg_le_neg_iff]
    constructor
    · rintro ⟨hx, hx2⟩
      exact ⟨hx, fun y hy => hx2 ▸ hy.1 2⟩
    · rintro ⟨hx, hmax⟩
      refine ⟨hx, le_antisymm ?_ (hx.1 2)⟩
      have := hmax 0 h0.1
      simpa using this
  · rw [affineDimension, direction_affineSpan]
    have hle : vectorSpan ℝ F3 ≤
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, y, hy, rfl⟩
      simp [hx.2, hy.2]
    have hne_top : vectorSpan ℝ F3 ≠ ⊤ := by
      intro htop
      have : (EuclideanSpace.single 2 1 : ℝ^3) ∈ vectorSpan ℝ F3 := htop ▸ Submodule.mem_top
      have := hle this
      simp at this
    have hspan : span ℝ (Set.range ![(EuclideanSpace.single 0 1 : ℝ^3),
        EuclideanSpace.single 1 1]) ≤ vectorSpan ℝ F3 := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro i
      fin_cases i
      · simpa using vsub_mem_vectorSpan ℝ h1 h0
      · simpa using vsub_mem_vectorSpan ℝ h2 h0
    have hli : LinearIndependent ℝ ![(EuclideanSpace.single 0 1 : ℝ^3),
        EuclideanSpace.single 1 1] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have e0 := congrArg (fun v : ℝ^3 => v 0) hst
      have e1 := congrArg (fun v : ℝ^3 => v 1) hst
      simp at e0 e1
      exact ⟨e0, e1⟩
    have hge : 2 ≤ Module.finrank ℝ (vectorSpan ℝ F3) := by
      have := Submodule.finrank_mono hspan
      rw [finrank_span_eq_card hli, Fintype.card_fin] at this
      exact this
    have hlt := Submodule.finrank_lt hne_top
    rw [finrank_euclideanSpace_fin] at hlt
    omega

theorem F3_not_cs : ¬ IsCentrallySymmetric F3 := by
  rintro ⟨c, hc⟩
  have h0 : (0 : ℝ^3) ∈ F3 := ⟨⟨fun i => by simp, by simp⟩, by simp⟩
  have h1 : (EuclideanSpace.single 0 1 : ℝ^3) ∈ F3 := by
    refine ⟨⟨fun i => ?_, by simp⟩, by simp⟩
    fin_cases i <;> simp
  have h2 : (EuclideanSpace.single 1 1 : ℝ^3) ∈ F3 := by
    refine ⟨⟨fun i => ?_, by simp⟩, by simp⟩
    fin_cases i <;> simp
  have a := hc _ h0
  have b := hc _ h1
  have c' := hc _ h2
  simp only [F3, P3, Set.mem_ofPred_eq] at a b c'
  have a1 := a.1.2
  have a2 := a.1.1 2
  have b0 := b.1.1 0
  have c1 := c'.1.1 1
  simp [two_smul] at a1 a2 b0 c1
  linarith

-- The simplex fails the facet condition.
example : ¬ HasCentrallySymmetricFacets P3 :=
  fun h => F3_not_cs (h _ F3_isFacet)

end ShowcaseChecks
