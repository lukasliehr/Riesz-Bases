module

public import RieszBases.Sufficiency.Folding.Lower

@[expose] public section

/-!
# A finite number of modulated systems

The product proof from A1 still works with a redundant ambient matrix
on the finite coordinate. We bound the full synthesis by the finite
sum estimate and retain the original two chain arguments.
-/
open MeasureTheory Set Finset Filter

noncomputable section
namespace RieszBases.Criterion

open Folding

variable {X Y I L : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {φ : I → X → ℂ} {ψ : I → L → Y → ℂ} {S : Set (Y × X)}
    {D : I → Set Y} {Γ : I → Set L}

theorem prod_memLp {f : X → ℂ} {g : Y → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν)
    :
    MemLp (fun p : X × Y => f p.1 * g p.2) 2 (μ.prod ν) := by
  refine (memLp_two_iff_integrable_sq_norm
    ((hf.comp_fst ν).aestronglyMeasurable.mul (hg.comp_snd μ).aestronglyMeasurable)).mpr ?_
  simpa only [Pi.mul_apply,norm_mul,mul_pow] using (memLp_sq hf).mul_prod (memLp_sq hg)

theorem tensor_upper [Fintype I] (hφ : ∀ i, MemLp (φ i) 2 μ)
    (hψ : ∀ i, IsRieszFamily ν (ψ i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ s t a, val ((ν.prod μ).restrict S) (tensor φ ψ) s t a ≤ B * mass s t a := by
  let row := fun i (t : Finset L) (a : L → ℂ) (z : Y × X) =>
    ∑ j ∈ t, a j * tensor φ ψ (i,j) z
  let Good := fun i (B : ℝ) => ∀ (t : Finset L) (a : L → ℂ),
    ∫ z, ‖row i t a z‖ ^ 2 ∂ν.prod μ ≤ B * ∑ j ∈ t, ‖a j‖ ^ 2
  have he (i : I) : ∃ B, Good i B := by
    obtain ⟨_,B,_,_,hb⟩ := (hψ i).bounds
    refine ⟨B * ∫ x, ‖φ i x‖ ^ 2 ∂μ,fun t a => ?_⟩
    have eq (z : Y × X) :
        ‖row i t a z‖ ^ 2 = ‖∑ j ∈ t, a j * ψ i j z.1‖ ^ 2 * ‖φ i z.2‖ ^ 2 := by
      unfold row
      simp only [tensor,← mul_assoc,← Finset.sum_mul,norm_mul,mul_pow]
    simp_rw [eq]
    rw [integral_prod_mul (fun y => ‖∑ j ∈ t, a j * ψ i j y‖ ^ 2)
      (fun x => ‖φ i x‖ ^ 2),mul_right_comm B]
    exact mul_le_mul_of_nonneg_right (hb t a).2 (integral_norm_sq_nonneg _)
  have hmono (i : I) (C B : ℝ) (h : C ≤ B) (hC : Good i C) : Good i B :=
    fun t a => (hC t a).trans (mul_le_mul_of_nonneg_right h
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  obtain ⟨B,hB,hb⟩ := uniform_bound Good hmono Set.finite_univ (fun i _ => he i)
  refine ⟨(Fintype.card I + 1 : ℝ) * B, by positivity, ?_⟩
  intro s t a
  have ht (p : I × L) : MemLp (tensor φ ψ p) 2 (ν.prod μ) :=
    prod_memLp ((hψ _).memLp _) (hφ _)
  have hi := memLp_sq (syn_memLp ht s t a)
  let r := fun i => row i t (fun j => a (i,j))
  have hr (i : I) : Integrable (fun z => ‖r i z‖ ^ 2) (ν.prod μ) :=
    memLp_sq (memLp_sum_mul (fun j => ht (i,j)) t _)
  unfold Folding.val
  refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
  calc
    _ ≤ ∫ z, (Fintype.card I + 1 : ℝ) * ∑ i ∈ s, ‖r i z‖ ^ 2 ∂ν.prod μ := by
      refine integral_mono hi ((integrable_finsetSum s fun i _ => hr i).const_mul _) ?_
      intro z
      change ‖∑ i ∈ s, r i z‖ ^ 2 ≤ _
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      refine (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ‖r i z‖)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (Finset.card_le_univ _))
        (le_add_of_nonneg_right zero_le_one)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hr i),mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold mass
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hb i (Set.mem_univ _) _ _


theorem tensor_basis_finite [Fintype I] [Finite X] [Countable L]
    (hS : MeasurableSet S) (hD : ∀ i, MeasurableSet (D i))
    (hchain : ∀ i j, D i ⊆ D j ∨ D j ⊆ D i)
    (hφ : ∀ i, MemLp (φ i) 2 μ) (hψ : ∀ i, IsRieszFamily ν (ψ i))
    (he : ∀ y, IsRieszFamily (μ.restrict (sectionAt S y))
      (fun i : {i | y ∈ D i} => φ i))
    (hb : ∀ i, IsRieszFamily (ν.restrict (D i)) (fun j : Γ i => ψ i j)) :
    IsRieszFamily ((ν.prod μ).restrict S)
      (fun p : {p : I × L | p.2 ∈ Γ p.1} => tensor φ ψ p) := by
  have ht (p : I × L) : MemLp (tensor φ ψ p) 2 (ν.prod μ) :=
    prod_memLp ((hψ _).memLp _) (hφ _)
  have hfib : (Set.range (fun y => (sectionAt S y,{i | y ∈ D i}))).Finite := Set.toFinite _
  refine ⟨inferInstance, fun p => (ht p).restrict _,
    tensor_complete hS hD (Set.finite_range _) hchain hφ ht (fun y => (he y).complete)
      (fun i => (hb i).complete), ?_⟩
  obtain ⟨A,hA,h₁⟩ := uniform_bound (fun p : Set X × Set I =>
    LowerOn (μ.restrict p.1) φ p.2) (fun _ _ _ h h' => h'.mono h) hfib
    (by rintro _ ⟨y,rfl⟩; exact lowerOn_exists (he y))
  obtain ⟨B,hB,h₂⟩ := uniform_bound (fun i => LowerOn (ν.restrict (D i)) (ψ i) (Γ i))
    (fun _ _ _ h h' => h'.mono h) (Set.finite_univ (α := I))
    (fun i _ => lowerOn_exists (hb i))
  obtain ⟨C,hC,hU⟩ := tensor_upper (S := S) hφ hψ
  obtain ⟨K,hK,hl⟩ := tensor_lower hA hB hC hS (fun i => (hψ i).memLp) ht hD
    (Set.finite_range _) hchain (fun y => h₁ _ (Set.mem_range_self y)) (Γ := Γ)
    (fun i => h₂ _ (Set.mem_univ _)) hU
  exact bounds_of_rect hK hl hU

end RieszBases.Criterion
