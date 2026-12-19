module

public import RieszBases.Spectral.Herglotz

@[expose] public section

/-!
# The multiplication model of a unitary representation of `ℤ^d`

For a unitary representation `S` of `ℤ^d` on a Hilbert space `H` and a vector `f`, the function
`k ↦ ⟪f, S k f⟫` is positive definite; its Herglotz measure `μ_f` gives an isometry
`W_f : L²(μ_f) → H` with `W_f (mFourier n) = S n f`, which intertwines multiplication by
`mFourier k` with `S k`. Decomposing `H` into orthogonal cyclic subspaces gives the model.
-/

open MeasureTheory Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal ComplexOrder

namespace RieszBases

noncomputable local instance instMeasureSpaceUnitAddCircleModel : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {d : ℕ}

/-- A unitary representation of `ℤ^d`. -/
structure UnitaryRepZd (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The operators. -/
  S : (Fin d → ℤ) → H →L[ℂ] H
  map_zero : S 0 = ContinuousLinearMap.id ℂ H
  map_add : ∀ m n, S (m + n) = (S m).comp (S n)
  norm_map : ∀ n x, ‖S n x‖ = ‖x‖

namespace UnitaryRepZd

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : UnitaryRepZd d H)

/-- `S n` as a linear isometry. -/
def iso (n : Fin d → ℤ) : H →ₗᵢ[ℂ] H := { toLinearMap := (R.S n).toLinearMap, norm_map' := R.norm_map n }

theorem inner_map_map (n : Fin d → ℤ) (x y : H) : ⟪R.S n x, R.S n y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (R.iso n).inner_map_map x y

theorem S_neg_S (n : Fin d → ℤ) (x : H) : R.S (-n) (R.S n x) = x := by
  have h := R.map_add (-n) n
  rw [neg_add_cancel, R.map_zero] at h
  exact (congrArg (fun T : H →L[ℂ] H => T x) h).symm

theorem S_S_neg (n : Fin d → ℤ) (x : H) : R.S n (R.S (-n) x) = x := by
  simpa using R.S_neg_S (-n) x

theorem inner_S_left (n : Fin d → ℤ) (x y : H) : ⟪R.S n x, y⟫_ℂ = ⟪x, R.S (-n) y⟫_ℂ := by
  conv_lhs => rw [← R.S_S_neg n y]
  exact R.inner_map_map n x (R.S (-n) y)

theorem S_apply_add (m n : Fin d → ℤ) (x : H) : R.S (m + n) x = R.S m (R.S n x) := by
  rw [R.map_add]; rfl

/-- `⟪S m f, S n f⟫ = ⟪f, S (n - m) f⟫`. -/
theorem inner_S_S (m n : Fin d → ℤ) (f : H) :
    ⟪R.S m f, R.S n f⟫_ℂ = ⟪f, R.S (n - m) f⟫_ℂ := by
  rw [← R.inner_map_map m f (R.S (n - m) f), ← R.S_apply_add, add_sub_cancel]

/-- The function `k ↦ ⟪f, S k f⟫` is positive definite. -/
theorem isPosDefFun_inner (f : H) : IsPosDefFun fun k => ⟪f, R.S k f⟫_ℂ := by
  intro S c
  have h : ∑ m ∈ S, ∑ n ∈ S, conj (c n) * c m * ⟪f, R.S (m - n) f⟫_ℂ =
      ⟪∑ n ∈ S, c n • R.S n f, ∑ m ∈ S, c m • R.S m f⟫_ℂ := by
    rw [sum_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_left, inner_smul_right, R.inner_S_S]
    ring
  rw [h, inner_self_eq_norm_sq_to_K]
  exact pow_nonneg (RCLike.ofReal_nonneg.2 (norm_nonneg _)) 2

end UnitaryRepZd

/-! ### Multiplication operators on `L²` -/

section MulOp

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

theorem memLp_mul_bounded {ψ : α → ℂ} (hψ : Measurable ψ) {C : ℝ} (hC : ∀ a, ‖ψ a‖ ≤ C)
    (F : Lp ℂ 2 μ) : MemLp (fun a => ψ a * F a) 2 μ :=
  (Lp.memLp F).of_le_mul (hψ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
    (ae_of_all _ fun a => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC a) (norm_nonneg _))

/-- Multiplication by a bounded measurable function on `L²(μ)`. -/
noncomputable def mulL2 (ψ : α → ℂ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ a, ‖ψ a‖ ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun F => (memLp_mul_bounded μ hψ hC F).toLp _
      map_add' := fun F G => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul_bounded μ hψ hC (F + G)).coeFn_toLp, Lp.coeFn_add F G,
          Lp.coeFn_add ((memLp_mul_bounded μ hψ hC F).toLp _)
            ((memLp_mul_bounded μ hψ hC G).toLp _),
          (memLp_mul_bounded μ hψ hC F).coeFn_toLp, (memLp_mul_bounded μ hψ hC G).coeFn_toLp]
          with a h1 h2 h3 h4 h5
        rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, mul_add]
      map_smul' := fun c F => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul_bounded μ hψ hC (c • F)).coeFn_toLp, Lp.coeFn_smul c F,
          Lp.coeFn_smul c ((memLp_mul_bounded μ hψ hC F).toLp _),
          (memLp_mul_bounded μ hψ hC F).coeFn_toLp] with a h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h4, h2, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    C fun F => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_mul_bounded μ hψ hC F).coeFn_toLp] with a h1
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [h1, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC a) (norm_nonneg _)

theorem coeFn_mulL2 (ψ : α → ℂ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ a, ‖ψ a‖ ≤ C)
    (F : Lp ℂ 2 μ) : mulL2 μ ψ hψ C hC F =ᵐ[μ] fun a => ψ a * F a :=
  (memLp_mul_bounded μ hψ hC F).coeFn_toLp

end MulOp

/-! ### Monomials in `L²(μ)` -/

section Monomials

variable (μ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ]

theorem norm_mFourier_apply (n : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) : ‖mFourier n θ‖ = 1 := by
  simp [mFourier, norm_prod, Circle.norm_coe]

/-- The monomial `mFourier n` as an element of `L²(μ)`. -/
noncomputable def monoLp (n : Fin d → ℤ) : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ (mFourier n)

theorem coeFn_monoLp (n : Fin d → ℤ) : monoLp μ n =ᵐ[μ] mFourier n :=
  ContinuousMap.coeFn_toLp μ (mFourier n)

theorem inner_monoLp (m n : Fin d → ℤ) :
    ⟪monoLp μ m, monoLp μ n⟫_ℂ = ∫ θ, mFourier (n - m) θ ∂μ := by
  rw [monoLp, monoLp, ContinuousMap.inner_toLp]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  show mFourier n θ * conj (mFourier m θ) = mFourier (n - m) θ
  rw [← mFourier_neg, ← mFourier_add, ← sub_eq_add_neg]

theorem dense_span_monoLp : Dense (Submodule.span ℂ (Set.range (monoLp μ)) : Set (Lp ℂ 2 μ)) := by
  have h1 : Dense (Submodule.span ℂ (Set.range (mFourier (d := Fin d))) :
      Set C(UnitAddTorus (Fin d), ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 span_mFourier_closure_eq_top
  have h2 := (ContinuousMap.toLp_denseRange (𝕜 := ℂ) (E := ℂ) (p := 2) μ
    ENNReal.ofNat_ne_top).dense_image (ContinuousMap.toLp 2 μ ℂ).continuous h1
  have h3 : (ContinuousMap.toLp 2 μ ℂ : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] Lp ℂ 2 μ) ''
      (Submodule.span ℂ (Set.range (mFourier (d := Fin d))) : Set C(UnitAddTorus (Fin d), ℂ)) =
      (Submodule.span ℂ (Set.range (monoLp μ)) : Set (Lp ℂ 2 μ)) := by
    have hc : ⇑(ContinuousMap.toLp 2 μ ℂ : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] Lp ℂ 2 μ) =
        ⇑((ContinuousMap.toLp 2 μ ℂ : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] Lp ℂ 2 μ).toLinearMap) :=
      rfl
    rw [hc, ← Submodule.map_coe, Submodule.map_span, ← Set.range_comp]
    rfl
  rwa [h3] at h2

end Monomials

/-- Linear combinations of two families with the same Gram matrix have the same norm. -/
theorem norm_linearCombination_eq {ι E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (a : ι → E₁) (b : ι → E₂)
    (h : ∀ i j, ⟪a i, a j⟫_ℂ = ⟪b i, b j⟫_ℂ) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ b c‖ = ‖Finsupp.linearCombination ℂ a c‖ := by
  have hin : ⟪Finsupp.linearCombination ℂ a c, Finsupp.linearCombination ℂ a c⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ b c, Finsupp.linearCombination ℂ b c⟫_ℂ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hin
  have := congrArg RCLike.re hin
  simp only [← RCLike.ofReal_pow, RCLike.ofReal_re] at this
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this).symm

/-! ### Cyclic subspaces -/

namespace UnitaryRepZd

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : UnitaryRepZd d H)

/-- The spectral measure of `f` (Herglotz measure of `k ↦ ⟪f, S k f⟫`). -/
noncomputable def specMeasure (f : H) : Measure (UnitAddTorus (Fin d)) :=
  Classical.choose (herglotz (R.isPosDefFun_inner f))

instance (f : H) : IsFiniteMeasure (R.specMeasure f) :=
  (Classical.choose_spec (herglotz (R.isPosDefFun_inner f))).1

omit [CompleteSpace H] in
theorem inner_S_eq_integral (f : H) (k : Fin d → ℤ) :
    ⟪f, R.S k f⟫_ℂ = ∫ θ, mFourier k θ ∂(R.specMeasure f) :=
  (Classical.choose_spec (herglotz (R.isPosDefFun_inner f))).2 k

omit [CompleteSpace H] in
theorem gram_eq (f : H) (m n : Fin d → ℤ) :
    ⟪monoLp (R.specMeasure f) m, monoLp (R.specMeasure f) n⟫_ℂ = ⟪R.S m f, R.S n f⟫_ℂ := by
  rw [inner_monoLp, ← R.inner_S_eq_integral, R.inner_S_S]

/-- The cyclic isometry `L²(μ_f) → H`, `mFourier n ↦ S n f`. -/
noncomputable def cyc (f : H) : Lp ℂ 2 (R.specMeasure f) →ₗᵢ[ℂ] H :=
  (Finsupp.linearCombination ℂ (fun n => R.S n f)).extendOfIsometry
    (e := Finsupp.linearCombination ℂ (monoLp (R.specMeasure f)))
    (by
      rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
      exact dense_span_monoLp _)
    (norm_linearCombination_eq _ _ (R.gram_eq f))

theorem cyc_monoLp (f : H) (n : Fin d → ℤ) : R.cyc f (monoLp (R.specMeasure f) n) = R.S n f := by
  have h := LinearMap.extendOfIsometry_eq (f := Finsupp.linearCombination ℂ (fun n => R.S n f))
    (e := Finsupp.linearCombination ℂ (monoLp (R.specMeasure f)))
    (by
      rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
      exact dense_span_monoLp _)
    (norm_linearCombination_eq _ _ (R.gram_eq f)) (Finsupp.single n 1)
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul] at h
  exact h

end UnitaryRepZd

/-- Multiplication by the character `mFourier k` on `L²(μ)`. -/
noncomputable def charOp (μ : Measure (UnitAddTorus (Fin d))) (k : Fin d → ℤ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mulL2 μ (mFourier k) (mFourier k).continuous.measurable 1
    fun θ => (norm_mFourier_apply k θ).le

theorem charOp_monoLp (μ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ]
    (k n : Fin d → ℤ) : charOp μ k (monoLp μ n) = monoLp μ (k + n) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2 μ _ (mFourier k).continuous.measurable 1
      (fun θ => (norm_mFourier_apply k θ).le) (monoLp μ n), coeFn_monoLp μ n,
    coeFn_monoLp μ (k + n)] with θ h1 h2 h3
  rw [charOp, h1, h2, h3, mFourier_add]

namespace UnitaryRepZd

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : UnitaryRepZd d H)

/-- The cyclic isometry intertwines multiplication by characters with the representation. -/
theorem cyc_charOp (f : H) (k : Fin d → ℤ) (g : Lp ℂ 2 (R.specMeasure f)) :
    R.cyc f (charOp (R.specMeasure f) k g) = R.S k (R.cyc f g) := by
  have h : (R.cyc f).toContinuousLinearMap.comp (charOp (R.specMeasure f) k) =
      (R.S k).comp (R.cyc f).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on (dense_span_monoLp _) ?_
    rintro _ ⟨n, rfl⟩
    simp only [ContinuousLinearMap.coe_comp, LinearIsometry.coe_toContinuousLinearMap,
      Function.comp_apply, charOp_monoLp, cyc_monoLp, S_apply_add]
  exact congrArg (fun T : Lp ℂ 2 (R.specMeasure f) →L[ℂ] H => T g) h

/-- The range of the cyclic isometry lies in the closed span of the orbit. -/
theorem range_cyc_subset (f : H) :
    Set.range (R.cyc f) ⊆
      ((Submodule.span ℂ (Set.range fun n => R.S n f)).topologicalClosure : Set H) := by
  rintro _ ⟨g, rfl⟩
  have hg : g ∈ closure (Submodule.span ℂ (Set.range (monoLp (R.specMeasure f))) :
      Set (Lp ℂ 2 (R.specMeasure f))) := by
    rw [(dense_span_monoLp _).closure_eq]; trivial
  have himg : R.cyc f '' (Submodule.span ℂ (Set.range (monoLp (R.specMeasure f))) :
      Set (Lp ℂ 2 (R.specMeasure f))) ⊆ (Submodule.span ℂ (Set.range fun n => R.S n f) : Set H) := by
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      rw [cyc_monoLp]
      exact Submodule.subset_span ⟨n, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [_root_.map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [_root_.map_smul]; exact Submodule.smul_mem _ a hx
  have := image_closure_subset_closure_image (R.cyc f).continuous (Set.mem_image_of_mem _ hg)
  rw [Submodule.topologicalClosure_coe]
  exact closure_mono himg this

/-! ### Decomposition into cyclic subspaces -/

section Decomposition

/-- The closed subspace generated by the orbits of `x 0, …, x (k-1)`. -/
noncomputable def genSub (x : ℕ → H) (k : ℕ) : Submodule ℂ H :=
  (Submodule.span ℂ {y | ∃ n, ∃ j < k, y = R.S n (x j)}).topologicalClosure

omit [CompleteSpace H] in
theorem genSub_mono (x : ℕ → H) {k l : ℕ} (h : k ≤ l) : R.genSub x k ≤ R.genSub x l :=
  Submodule.topologicalClosure_mono
    (Submodule.span_mono fun _ ⟨n, j, hj, hy⟩ => ⟨n, j, lt_of_lt_of_le hj h, hy⟩)

omit [CompleteSpace H] in
theorem S_mem_genSub (x : ℕ → H) (k : ℕ) {y : H} (hy : y ∈ R.genSub x k) (m : Fin d → ℤ) :
    R.S m y ∈ R.genSub x k := by
  set A := Submodule.span ℂ {y | ∃ n, ∃ j < k, y = R.S n (x j)} with hA
  have hspan : ∀ z ∈ A, R.S m z ∈ A := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n, j, hj, rfl⟩ := hz
      exact Submodule.subset_span ⟨m + n, j, hj, by rw [S_apply_add]⟩
    | zero => simp
    | add a b _ _ ha hb => rw [_root_.map_add]; exact A.add_mem ha hb
    | smul c a _ ha => rw [_root_.map_smul]; exact A.smul_mem c ha
  have hy' : y ∈ closure (A : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hy
  have h1 := image_closure_subset_closure_image (R.S m).continuous (Set.mem_image_of_mem _ hy')
  have h2 : R.S m '' (A : Set H) ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩; exact hspan z hz
  show R.S m y ∈ (A.topologicalClosure : Set H)
  rw [Submodule.topologicalClosure_coe]
  exact closure_mono h2 h1

omit [CompleteSpace H] in
theorem S_mem_genSub_orthogonal (x : ℕ → H) (k : ℕ) {y : H} (hy : y ∈ (R.genSub x k)ᗮ)
    (m : Fin d → ℤ) : R.S m y ∈ (R.genSub x k)ᗮ := by
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro u hu
  have h := R.inner_S_left (-m) u y
  rw [neg_neg] at h
  rw [← h]
  exact hy _ (R.S_mem_genSub x k hu (-m))

instance hasOrthogonalProjection_genSub (x : ℕ → H) (k : ℕ) :
    (R.genSub x k).HasOrthogonalProjection := by
  have : CompleteSpace (R.genSub x k) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

/-- The new cyclic vectors `g k = x k - P_{M_k} x k`. -/
noncomputable def cycVec (x : ℕ → H) (k : ℕ) : H :=
  x k - (R.genSub x k).starProjection (x k)

theorem cycVec_mem_orthogonal (x : ℕ → H) (k : ℕ) : R.cycVec x k ∈ (R.genSub x k)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal (x k)

theorem range_cyc_cycVec_orthogonal (x : ℕ → H) (k : ℕ) :
    Set.range (R.cyc (R.cycVec x k)) ⊆ ((R.genSub x k)ᗮ : Set H) := by
  refine (R.range_cyc_subset _).trans ?_
  rw [Submodule.topologicalClosure_coe]
  refine closure_minimal ?_ (Submodule.isClosed_orthogonal _)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, rfl⟩
  exact R.S_mem_genSub_orthogonal x k (R.cycVec_mem_orthogonal x k) n

theorem range_cyc_cycVec_genSub (x : ℕ → H) (k : ℕ) :
    Set.range (R.cyc (R.cycVec x k)) ⊆ (R.genSub x (k + 1) : Set H) := by
  refine (R.range_cyc_subset _).trans ?_
  rw [Submodule.topologicalClosure_coe]
  refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, rfl⟩
  simp only [cycVec, _root_.map_sub, SetLike.mem_coe]
  refine Submodule.sub_mem _ ?_ ?_
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, k, Nat.lt_succ_self k, rfl⟩)
  · exact R.genSub_mono x (Nat.le_succ k)
      (R.S_mem_genSub x k (Submodule.starProjection_apply_mem _ _) n)

theorem orthogonalFamily_cyc (x : ℕ → H) :
    OrthogonalFamily ℂ (fun k => Lp ℂ 2 (R.specMeasure (R.cycVec x k)))
      fun k => R.cyc (R.cycVec x k) := by
  intro i j hij v w
  rcases lt_or_gt_of_ne hij with h | h
  · have hv : R.cyc (R.cycVec x i) v ∈ R.genSub x j :=
      R.genSub_mono x (Nat.succ_le_of_lt h) (R.range_cyc_cycVec_genSub x i ⟨v, rfl⟩)
    have hw : R.cyc (R.cycVec x j) w ∈ (R.genSub x j)ᗮ :=
      R.range_cyc_cycVec_orthogonal x j ⟨w, rfl⟩
    exact (Submodule.mem_orthogonal _ _).1 hw _ hv
  · have hw : R.cyc (R.cycVec x j) w ∈ R.genSub x i :=
      R.genSub_mono x (Nat.succ_le_of_lt h) (R.range_cyc_cycVec_genSub x j ⟨w, rfl⟩)
    have hv : R.cyc (R.cycVec x i) v ∈ (R.genSub x i)ᗮ :=
      R.range_cyc_cycVec_orthogonal x i ⟨v, rfl⟩
    rw [inner_eq_zero_symm]
    exact (Submodule.mem_orthogonal _ _).1 hv _ hw

theorem genSub_le_closure (x : ℕ → H) (k : ℕ) :
    R.genSub x k ≤
      (⨆ i, LinearMap.range (R.cyc (R.cycVec x i)).toLinearMap).topologicalClosure := by
  induction k with
  | zero =>
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    exact Submodule.span_le.2 fun _ ⟨_, j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, j, hj, rfl⟩))
    · have h1 : R.S n (x j) = R.S n ((R.genSub x j).starProjection (x j)) +
          R.cyc (R.cycVec x j) (monoLp _ n) := by
        rw [cyc_monoLp, cycVec, _root_.map_sub]; abel
      rw [h1]
      refine Submodule.add_mem _ (ih (R.S_mem_genSub x j
        (Submodule.starProjection_apply_mem _ _) n)) ?_
      exact Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _))

theorem isHilbertSum_cyc (x : ℕ → H) (hx : DenseRange x) :
    IsHilbertSum ℂ (fun k => Lp ℂ 2 (R.specMeasure (R.cycVec x k)))
      fun k => R.cyc (R.cycVec x k) := by
  refine IsHilbertSum.mk (R.orthogonalFamily_cyc x) ?_
  intro y _
  set T := (⨆ i, LinearMap.range (R.cyc (R.cycVec x i)).toLinearMap).topologicalClosure
  have hrange : Set.range x ⊆ (T : Set H) := by
    rintro _ ⟨k, rfl⟩
    refine R.genSub_le_closure x (k + 1) (Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨0, k, Nat.lt_succ_self k, ?_⟩))
    rw [R.map_zero]; rfl
  have : y ∈ closure (T : Set H) := closure_mono hrange (hx y)
  rwa [(Submodule.isClosed_topologicalClosure _).closure_eq] at this

end Decomposition

end UnitaryRepZd

/-- `charOp n` and `charOp (-n)` are adjoint. -/
theorem inner_charOp (μ : Measure (UnitAddTorus (Fin d))) (n : Fin d → ℤ) (g w : Lp ℂ 2 μ) :
    ⟪charOp μ n g, w⟫_ℂ = ⟪g, charOp μ (-n) w⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2 μ _ (mFourier n).continuous.measurable 1
      (fun θ => (norm_mFourier_apply n θ).le) g,
    coeFn_mulL2 μ _ (mFourier (-n)).continuous.measurable 1
      (fun θ => (norm_mFourier_apply (-n) θ).le) w] with θ h1 h2
  rw [charOp, charOp, h1, h2]
  simp only [RCLike.inner_apply, map_mul, mFourier_neg]
  ring

namespace UnitaryRepZd

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : UnitaryRepZd d H) [TopologicalSpace.SeparableSpace H]

/-- A dense sequence in `H`. -/
noncomputable def denseSeq : ℕ → H := Classical.choose (TopologicalSpace.exists_dense_seq H)

omit [CompleteSpace H] in
theorem denseRange_denseSeq : DenseRange (denseSeq (H := H)) :=
  Classical.choose_spec (TopologicalSpace.exists_dense_seq H)

/-- The measures of the spectral model. -/
noncomputable def modelMeasure (k : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  R.specMeasure (R.cycVec denseSeq k)

instance (k : ℕ) : IsFiniteMeasure (R.modelMeasure k) := by
  unfold modelMeasure; infer_instance

/-- The unitary of the spectral model `H ≅ ⨁ₖ L²(μₖ)`. -/
noncomputable def modelV : H ≃ₗᵢ[ℂ] lp (fun k => Lp ℂ 2 (R.modelMeasure k)) 2 :=
  (R.isHilbertSum_cyc denseSeq denseRange_denseSeq).linearIsometryEquiv

theorem inner_modelV_apply (z : H) (k : ℕ) (w : Lp ℂ 2 (R.modelMeasure k)) :
    ⟪R.modelV z k, w⟫_ℂ = ⟪z, R.cyc (R.cycVec denseSeq k) w⟫_ℂ := by
  classical
  have hsymm : (R.modelV).symm (lp.single 2 k w) = R.cyc (R.cycVec denseSeq k) w :=
    (R.isHilbertSum_cyc denseSeq denseRange_denseSeq).linearIsometryEquiv_symm_apply_single w
  calc ⟪R.modelV z k, w⟫_ℂ = ⟪R.modelV z, lp.single 2 k w⟫_ℂ := (lp.inner_single_right _ _ _).symm
    _ = ⟪R.modelV z, R.modelV ((R.modelV).symm (lp.single 2 k w))⟫_ℂ := by
        rw [LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪z, (R.modelV).symm (lp.single 2 k w)⟫_ℂ := (R.modelV).inner_map_map _ _
    _ = ⟪z, R.cyc (R.cycVec denseSeq k) w⟫_ℂ := by rw [hsymm]

/-- The model intertwines `S n` with multiplication by `mFourier n`. -/
theorem modelV_S (n : Fin d → ℤ) (y : H) (k : ℕ) :
    R.modelV (R.S n y) k = charOp (R.modelMeasure k) n (R.modelV y k) := by
  refine ext_inner_right ℂ fun w => ?_
  have h1 : R.S (-n) (R.cyc (R.cycVec denseSeq k) w) =
      R.cyc (R.cycVec denseSeq k) (charOp (R.modelMeasure k) (-n) w) :=
    (R.cyc_charOp (R.cycVec denseSeq k) (-n) w).symm
  rw [inner_modelV_apply, inner_S_left, h1, ← inner_modelV_apply, inner_charOp]

end UnitaryRepZd

end RieszBases
