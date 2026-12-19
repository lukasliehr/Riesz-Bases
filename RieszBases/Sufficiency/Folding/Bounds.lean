module

public import RieszBases.Planar.FunHilbert

@[expose] public section

/-!
# Estimates for subfamilies with ambient indices

We use rectangular finite sums when combining systems. The coefficients
outside the selected frequencies are extended by zero.
-/

open MeasureTheory Set Finset Filter
open scoped ComplexConjugate

noncomputable section
namespace RieszBases.Folding

variable {X I J : Type*} [MeasurableSpace X] {μ : Measure X}
  {φ : I → X → ℂ} {Γ : Set I} {C : ℝ}

/-- The reciprocal of the lower Riesz bound controls coefficient energy. -/
def LowerOn (μ : Measure X) (φ : I → X → ℂ) (Γ : Set I) (C : ℝ) : Prop :=
  ∀ (s : Finset I) (a : I → ℂ), (∀ i ∈ s, i ∉ Γ → a i = 0) →
    ∑ i ∈ s, ‖a i‖ ^ 2 ≤ C * ∫ x, ‖∑ i ∈ s, a i * φ i x‖ ^ 2 ∂μ

theorem LowerOn.mono {D : ℝ} (h : LowerOn μ φ Γ C) (hCD : C ≤ D) :
    LowerOn μ φ Γ D := by
  intro s a ha
  exact (h s a ha).trans (mul_le_mul_of_nonneg_right hCD (integral_norm_sq_nonneg _))

/-- Uniformize positive bounds over a finite set of systems. -/
theorem uniform_bound {T : Type*} (p : T → ℝ → Prop)
    (mono : ∀ t C D, C ≤ D → p t C → p t D)
    {s : Set T} (hs : s.Finite) (h : ∀ t ∈ s, ∃ C : ℝ, p t C) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ s, p t C := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨A, hA⟩ := h a (Set.mem_insert _ _)
    obtain ⟨B, hB, h'⟩ := ih (fun t ht => h t (Set.mem_insert_of_mem _ ht))
    refine ⟨max A B, hB.trans_le (le_max_right _ _), ?_⟩
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact mono _ _ _ (le_max_left _ _) hA
    · exact mono _ _ _ (le_max_right _ _) (h' _ ht)

theorem lowerOn_exists (h : IsRieszFamily μ (fun i : Γ => φ i)) :
    ∃ C, LowerOn μ φ Γ C := by
  classical
  obtain ⟨α, β, hα, _, hb⟩ := h.bounds
  refine ⟨α⁻¹, ?_⟩
  intro s a ha
  rw [← div_eq_inv_mul, le_div_iff₀ hα, mul_comm]
  have hsum {M : Type} [AddCommMonoid M] (f : I → M)
      (hf : ∀ i ∈ s, i ∉ Γ → f i = 0) :
      ∑ i ∈ s.subtype (· ∈ Γ), f i = ∑ i ∈ s, f i := by
    rw [Finset.sum_subtype_eq_sum_filter]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' =>
      hf i hi (fun h => hi' (Finset.mem_filter.mpr ⟨hi, h⟩))
  have h1 := hsum (fun i => ‖a i‖ ^ 2) (fun i hi hn => by simp [ha i hi hn])
  have h2 (x : X) := hsum (fun i => a i * φ i x) (fun i hi hn => by simp [ha i hi hn])
  have hl := (hb (s.subtype (· ∈ Γ)) (fun i => a i)).1
  simp_rw [h1, h2] at hl
  exact hl


/-- Bounds for all rectangular sums with the right support suffice. -/
theorem bounds_of_rect {f : I × J → X → ℂ} {Γ : Set (I × J)} {B : ℝ} (hC : 0 < C)
    (hl : ∀ (s : Finset I) (t : Finset J) (a : I × J → ℂ),
      (∀ i ∈ s, ∀ j ∈ t, (i,j) ∉ Γ → a (i,j) = 0) →
      ∑ i ∈ s, ∑ j ∈ t, ‖a (i,j)‖ ^ 2 ≤
        C * ∫ x, ‖∑ i ∈ s, ∑ j ∈ t, a (i,j) * f (i,j) x‖ ^ 2 ∂μ)
    (hu : ∀ (s : Finset I) (t : Finset J) (a : I × J → ℂ),
      ∫ x, ‖∑ i ∈ s, ∑ j ∈ t, a (i,j) * f (i,j) x‖ ^ 2 ∂μ ≤
        B * ∑ i ∈ s, ∑ j ∈ t, ‖a (i,j)‖ ^ 2) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ RieszBounds μ (fun i : Γ => f i) α β := by
  classical
  refine ⟨C⁻¹, max C⁻¹ B, inv_pos.mpr hC, le_max_left _ _, ?_⟩
  intro u c
  let v : Finset (I × J) := u.image Subtype.val
  let s := v.image Prod.fst
  let t := v.image Prod.snd
  let a := fun p : I × J => if hp : p ∈ Γ then
    (if (⟨p,hp⟩ : Γ) ∈ u then c ⟨p,hp⟩ else 0) else 0
  have ha (p : I × J) (hp : p ∉ v) : a p = 0 := by
    unfold a
    split
    · exact ite_eq_right fun h => hp (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    · rfl
  have hv : v ⊆ s ×ˢ t := fun p hp => Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hsum {M : Type} [AddCommMonoid M] (g : I × J → ℂ → M) (hg : ∀ p, g p 0 = 0) :
      ∑ i ∈ s, ∑ j ∈ t, g (i,j) (a (i,j)) = ∑ p ∈ u, g p (c p) := by
    rw [← Finset.sum_product s t (fun p => g p (a p)),
      ← Finset.sum_subset hv (f := fun p => g p (a p)) (fun p _ hn => by rw [ha p hn, hg])]
    unfold v
    rw [Finset.sum_image (Subtype.val_injective.injOn)]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp [a, hp]
  have h1 := hsum (fun _ z => ‖z‖ ^ 2) (by simp)
  have h2 (x : X) := hsum (fun p z => z * f p x) (by simp)
  have l := hl s t a (fun i _ j _ hn => by simp [a, hn])
  have b := hu s t a
  simp_rw [h1, h2] at l b
  rw [inv_mul_le_iff₀ hC]
  exact ⟨l, b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

theorem memLp_sq {f : X → ℂ} (h : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

end RieszBases.Folding
