module

public import RieszBases.Sufficiency.Folding.Product

@[expose] public section

/-!
# Lower synthesis estimate on nested fibres
-/
open MeasureTheory Set Finset Filter

noncomputable section
namespace RieszBases.Folding

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {φ : I → X → ℂ} {ψ : I → J → Y → ℂ} {S : Set (Y × X)}
    {D : I → Set Y} {Γ : I → Set J}

def syn (f : I × J → X → ℂ) (s : Finset I) (t : Finset J) (a : I × J → ℂ)
    (x : X) := ∑ i ∈ s, ∑ j ∈ t, a (i,j) * f (i,j) x

def mass (s : Finset I) (t : Finset J) (a : I × J → ℂ) :=
  ∑ i ∈ s, ∑ j ∈ t, ‖a (i,j)‖ ^ 2

def val (μ : Measure X) (f : I × J → X → ℂ) (s : Finset I) (t : Finset J)
    (a : I × J → ℂ) := ∫ x, ‖syn f s t a x‖ ^ 2 ∂μ

omit [IsFiniteMeasure μ] in
theorem syn_memLp {f : I × J → X → ℂ} (hf : ∀ p, MemLp (f p) 2 μ)
    (s : Finset I) (t : Finset J) (a : I × J → ℂ) : MemLp (syn f s t a) 2 μ := by
  unfold syn
  simpa only [Finset.sum_product] using memLp_sum_mul hf (s ×ˢ t) a

theorem val_nonneg (μ : Measure X) (f : I × J → X → ℂ) (s : Finset I) (t : Finset J)
    (a : I × J → ℂ) : 0 ≤ val μ f s t a := integral_norm_sq_nonneg _

omit [IsFiniteMeasure μ] in
theorem val_split {f : I × J → X → ℂ} (hf : ∀ p, MemLp (f p) 2 μ)
    (s : Finset I) (t : Finset J) (a : I × J → ℂ) (P : I → Prop) [DecidablePred P] :
    val μ f (s.filter (fun i => ¬P i)) t a ≤
      2 * val μ f s t a + 2 * val μ f (s.filter P) t a := by
  unfold val
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
  · refine integral_mono (memLp_sq (syn_memLp hf _ _ _))
      (((memLp_sq (syn_memLp hf _ _ _)).const_mul _).add
      ((memLp_sq (syn_memLp hf _ _ _)).const_mul _)) ?_
    intro x
    have e : syn f (s.filter (fun i => ¬P i)) t a x =
        syn f s t a x - syn f (s.filter P) t a x := by
      exact eq_sub_of_add_eq' (Finset.sum_filter_add_sum_filter_not _ _ _)
    simp only [e]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (syn f s t a x)
      (syn f (s.filter P) t a x)) 2
    exact h.trans (by nlinarith [sq_nonneg (‖syn f s t a x‖ - ‖syn f (s.filter P) t a x‖)])
  · exact (memLp_sq (syn_memLp hf _ _ _)).const_mul _
  · exact (memLp_sq (syn_memLp hf _ _ _)).const_mul _


/-- Control the coefficients on the smallest remaining base set. -/
theorem tensor_step {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hS : MeasurableSet S) (hψ : ∀ i j, MemLp (ψ i j) 2 ν)
    (ht : ∀ p, MemLp (tensor φ ψ p) 2 (ν.prod μ))
    (he : ∀ y, LowerOn (μ.restrict (sectionAt S y)) φ {i | y ∈ D i} A)
    (hb : ∀ i, LowerOn (ν.restrict (D i)) (ψ i) (Γ i) B)
    (s : Finset I) (t : Finset J) (a : I × J → ℂ)
    (ha : ∀ i ∈ s, ∀ j ∈ t, j ∉ Γ i → a (i,j) = 0)
    (u : Finset I) (hu : u ⊆ s)
    (U : Set Y) (hm : MeasurableSet U)
    (heq : ∀ i ∈ u, D i = U) (hle : ∀ i ∈ s, U ⊆ D i) :
    mass u t a ≤ B * (A * val ((ν.prod μ).restrict S) (tensor φ ψ) s t a) := by
  let G := fun i y => ∑ j ∈ t, a (i,j) * ψ i j y
  let F := syn (tensor φ ψ) s t a
  let H := fun y => ∫ x in sectionAt S y, ‖F (y,x)‖ ^ 2 ∂μ
  have hi (i : I) := memLp_sq (memLp_sum_mul (hψ i) t (fun j => a (i,j)))
  have hiF := memLp_sq (syn_memLp ht s t a)
  have hiH : Integrable H ν := integrable_sections hS hiF
  have hval : val ((ν.prod μ).restrict S) (tensor φ ψ) s t a =
      ∫ y, H y ∂ν := integral_sections hS hiF
  have hsum : ∑ i ∈ u, ∫ y in U, ‖G i y‖ ^ 2 ∂ν ≤ A * ∫ y, H y ∂ν := by
    rw [← integral_finsetSum _ (fun i _ => (hi i).restrict)]
    calc
      _ ≤ ∫ y in U, A * H y ∂ν := by
        refine integral_mono_ae (integrable_finsetSum _ fun i _ => (hi i).restrict)
          ((hiH.const_mul A).restrict) ?_
        filter_upwards [ae_restrict_mem (μ := ν) hm] with y hy
        refine (Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans ?_
        have hl := he y s (fun i => G i y) (fun i hi hn => (hn (hle i hi hy)).elim)
        have eq (x : X) : F (y,x) = ∑ i ∈ s, G i y * φ i x := by
          simp [F, G, syn, tensor, Finset.sum_mul, mul_assoc]
        simpa only [H, eq] using hl
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hiH
          (Eventually.of_forall fun _ => integral_norm_sq_nonneg _)) hA.le
  rw [hval]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hB.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi' => ?_
  rw [← heq i hi']
  exact hb i t (fun j => a (i,j)) (ha i (hu hi'))


/-- Iterate the layer estimate. This gives a positive bound independent
of both sides of the finite rectangle and of its coefficients. -/
theorem tensor_lower {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hS : MeasurableSet S) (hψ : ∀ i j, MemLp (ψ i j) 2 ν)
    (ht : ∀ p, MemLp (tensor φ ψ p) 2 (ν.prod μ))
    (hD : ∀ i, MeasurableSet (D i))
    (hfin : (Set.range D).Finite)
    (hchain : ∀ i j, D i ⊆ D j ∨ D j ⊆ D i)
    (he : ∀ y, LowerOn (μ.restrict (sectionAt S y)) φ {i | y ∈ D i} A)
    (hb : ∀ i, LowerOn (ν.restrict (D i)) (ψ i) (Γ i) B)
    (hu : ∀ s t a, val ((ν.prod μ).restrict S) (tensor φ ψ) s t a ≤ C * mass s t a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset I) (t : Finset J) (a : I × J → ℂ),
      (∀ i ∈ s, ∀ j ∈ t, j ∉ Γ i → a (i,j) = 0) →
      mass s t a ≤ K * val ((ν.prod μ).restrict S) (tensor φ ψ) s t a := by
  classical
  let V := val ((ν.prod μ).restrict S) (tensor φ ψ)
  suffices h : ∀ r : Finset (Set Y), (↑r : Set (Set Y)) ⊆ Set.range D →
      ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset I) (t : Finset J) (a : I × J → ℂ),
        (∀ i ∈ s, ∀ j ∈ t, j ∉ Γ i → a (i,j) = 0) →
        (∀ i ∈ s, D i ∈ r) → mass s t a ≤ K * V s t a by
    obtain ⟨K, hK, h⟩ := h hfin.toFinset (by simp)
    exact ⟨K, hK, fun s t a ha => h s t a ha fun i _ =>
      hfin.mem_toFinset.mpr (Set.mem_range_self i)⟩
  intro r
  induction r using Finset.strongInductionOn with
  | _ r ih =>
    intro hr
    rcases r.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun s t a _ hs => ?_⟩
      have hs0 : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
        simpa [h] using hs i hi
      simp [hs0, mass, V, val, syn]
    obtain ⟨U, hU, hmin⟩ := r.finite_toSet.exists_minimal (by simpa using h)
    obtain ⟨k, hk⟩ := hr hU
    obtain ⟨K,hK,hl⟩ := ih (r.erase U) (Finset.erase_ssubset hU)
      (fun _ hx => hr (Finset.mem_of_mem_erase hx))
    refine ⟨B*A + K*(2+2*C*B*A), by positivity, ?_⟩
    intro s t a ha hs
    let P := fun i => D i = U
    let u := s.filter P
    let v := s.filter (fun i => ¬P i)
    have h₁ : mass u t a ≤ B * (A * V s t a) := by
      refine tensor_step hA hB hS hψ ht he hb s t a ha u (Finset.filter_subset _ _)
        U (hk ▸ hD k) (fun _ hx => (Finset.mem_filter.mp hx).2) ?_
      intro i hi
      exact (show U ⊆ D i ∨ D i ⊆ U by rw [← hk]; exact hchain k i).elim id
        (fun h => hmin (hs i hi) h)
    have h₂ : mass v t a ≤ K * V v t a :=
      hl v t a (fun i hi => ha i (Finset.mem_filter.mp hi).1)
        (fun i hi => Finset.mem_erase.mpr
          ⟨(Finset.mem_filter.mp hi).2, hs i (Finset.mem_filter.mp hi).1⟩)
    have h₃ : V v t a ≤ 2 * V s t a + 2 * V u t a :=
      val_split (fun p => (ht p).restrict S) s t a P
    have h₄ : V u t a ≤ C * (B * (A * V s t a)) :=
      (hu u t a).trans (mul_le_mul_of_nonneg_left h₁ hC.le)
    have hsum : mass s t a = mass u t a + mass v t a :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsum]
    exact (add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left
      (h₃.trans (add_le_add_right (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 2)) _))
        hK.le))).trans_eq (by ring)


/-- The product criterion, with no restriction on the lengths of
the chains and with empty frequency sets allowed. -/
theorem tensor_basis [Countable I] [Countable J]
    (hS : MeasurableSet S) (hD : ∀ i, MeasurableSet (D i))
    (hchain : ∀ i j, D i ⊆ D j ∨ D j ⊆ D i)
    (hφ : ∀ i, MemLp (φ i) 2 μ) (hψ : ∀ i j, MemLp (ψ i j) 2 ν)
    (ht : IsRieszFamily (ν.prod μ) (tensor φ ψ))
    (he : ∀ y, IsRieszFamily (μ.restrict (sectionAt S y))
      (fun i : {i | y ∈ D i} => φ i))
    (hb : ∀ i, IsRieszFamily (ν.restrict (D i)) (fun j : Γ i => ψ i j))
    (hfin : (Set.range (fun i => (D i, ψ i, Γ i))).Finite)
    (hfib : (Set.range (fun y => (sectionAt S y, {i | y ∈ D i}))).Finite) :
    IsRieszFamily ((ν.prod μ).restrict S)
      (fun p : {p : I × J | p.2 ∈ Γ p.1} => tensor φ ψ p) := by
  have hDfin : (Set.range D).Finite :=
    (hfin.image Prod.fst).subset fun i ⟨j,hj⟩ => ⟨_, Set.mem_range_self j, hj⟩
  refine ⟨inferInstance, fun p => (ht.memLp p).restrict _,
    tensor_complete hS hD hDfin hchain hφ ht.memLp (fun y => (he y).complete)
      (fun i => (hb i).complete), ?_⟩
  obtain ⟨A,hA,h₁⟩ := uniform_bound (fun p : Set X × Set I =>
    LowerOn (μ.restrict p.1) φ p.2) (fun _ _ _ h h' => h'.mono h) hfib
    (by rintro _ ⟨y,rfl⟩; exact lowerOn_exists (he y))
  obtain ⟨B,hB,h₂⟩ := uniform_bound (fun p : Set Y × (J → Y → ℂ) × Set J =>
    LowerOn (ν.restrict p.1) p.2.1 p.2.2) (fun _ _ _ h h' => h'.mono h) hfin
    (by rintro _ ⟨i,rfl⟩; exact lowerOn_exists (hb i))
  obtain ⟨_,C,h,h',hu⟩ := ht.bounds
  have hU (s : Finset I) (t : Finset J) (a : I × J → ℂ) :
      val ((ν.prod μ).restrict S) (tensor φ ψ) s t a ≤ C * mass s t a := by
    refine le_trans (setIntegral_le_integral (memLp_sq (syn_memLp ht.memLp s t a))
      (Eventually.of_forall fun _ => sq_nonneg _)) ?_
    simpa only [Finset.sum_product, mass, syn] using (hu (s ×ˢ t) a).2
  obtain ⟨K,hK,hl⟩ := tensor_lower hA hB (h.trans_le h') hS hψ ht.memLp hD hDfin hchain
    (fun y => h₁ _ (Set.mem_range_self y)) (Γ := Γ) (fun i => h₂ _ (Set.mem_range_self i)) hU
  exact bounds_of_rect hK hl hU

end RieszBases.Folding
