module

public import RieszBases.Necessity.Suspension.Mode

@[expose] public section

/-!
# Multiplication model for the suspension

The suspended Hilbert space is a Hilbert direct sum over one lattice index
and one integer Fourier index in the suspension variables. The proof of
completeness uses scalar Fourier coefficients against a dense sequence.
-/

open MeasureTheory Set Filter Topology UnitAddTorus ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  (R : UnitaryRepZd (n + 2) H)

theorem inner_phase (u : E^2) (x y : H) :
    ⟪phase R u x, phase R u y⟫_ℂ = ⟪x,y⟫_ℂ :=
  LinearIsometry.inner_map_map
    (⟨(phase R u).toLinearMap, norm_phase R u⟩ : H →ₗᵢ[ℂ] H) x y

theorem mode_orthogonal : OrthogonalFamily ℂ (fun _ : Index => H) (mode R) := by
  intro k l hkl x y
  have he : ⟪mode R k x, mode R l y⟫_ℂ =
      ⟪mFourierLp 2 k, mFourierLp 2 l⟫_ℂ * ⟪x,y⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mode R k x, coeFn_mode R l y, coeFn_mFourierLp 2 k,
      coeFn_mFourierLp 2 l] with s h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, inner_smul_left, inner_smul_right,
      inner_phase, RCLike.inner_apply]
    ring
  rw [he, orthonormal_mFourier.2 hkl, zero_mul]

theorem mode_complete {y : Space H} (hy : ∀ k x, ⟪mode R k x, y⟫_ℂ = 0) : y = 0 := by
  have hscalar : ∀ x : H, ∀ᵐ s ∂volume, ⟪phase R (tLift 2 s) x, y s⟫_ℂ = 0 := by
    intro x
    let f := fun s : T^2 => ⟪phase R (tLift 2 s) x, y s⟫_ℂ
    have hm : MemLp f 2 volume := by
      refine ((Lp.memLp y).norm.const_mul ‖x‖).mono' ?_ (ae_of_all _ fun s => ?_)
      · exact ((continuous_phase R x).stronglyMeasurable.comp_measurable
          measurableEmbedding_tLift.measurable).aestronglyMeasurable.inner
            (Lp.aestronglyMeasurable y)
      · exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_phase])
    have hz : hm.toLp f = 0 := by
      apply (mFourierBasis (d := Fin 2)).repr.injective
      rw [map_zero]
      refine lp.ext (funext fun k => ?_)
      rw [HilbertBasis.repr_apply_apply, coe_mFourierBasis]
      change ⟪mFourierLp 2 k, hm.toLp f⟫_ℂ = 0
      rw [← hy k x, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_mFourierLp 2 k, hm.coeFn_toLp, coeFn_mode R k x] with s h₁ h₂ h₃
      rw [h₁, h₂, h₃, inner_smul_left, RCLike.inner_apply, mul_comm]
    have hae := hm.coeFn_toLp
    rw [hz] at hae
    exact hae.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq H
  refine Lp.ext ?_
  filter_upwards [ae_all_iff.2 (fun i => hscalar (d i)), Lp.coeFn_zero H 2 volume] with s hs h₀
  have h : ∀ x : H, ⟪phase R (tLift 2 s) x, y s⟫_ℂ = 0 :=
    fun x => hd.induction_on x (isClosed_eq (by fun_prop) continuous_const) hs
  have h' := h (phase R (-tLift 2 s) (y s))
  rw [← phase_add, add_neg_cancel, phase_zero, inner_self_eq_zero] at h'
  rw [h', h₀]
  rfl

abbrev Block := ℕ × Index

abbrev Component (i : Block) : Type := Lp ℂ 2 (R.modelMeasure i.1)

def includeBlock (i : Block) : Component R i →ₗᵢ[ℂ] Space H :=
  (mode R i.2).comp (R.cyc (R.cycVec UnitaryRepZd.denseSeq i.1))

theorem block_orthogonal : OrthogonalFamily ℂ (Component R) (includeBlock R) := by
  rintro ⟨j,k⟩ ⟨j',k'⟩ h x y
  by_cases hk : k = k'
  · subst k'
    have hj : j ≠ j' := fun hj => h (by rw [hj])
    change ⟪mode R k _, mode R k _⟫_ℂ = 0
    rw [LinearIsometry.inner_map_map]
    exact R.orthogonalFamily_cyc UnitaryRepZd.denseSeq hj x y
  · exact mode_orthogonal R hk _ _

theorem blocks_sum : IsHilbertSum ℂ (Component R) (includeBlock R) := by
  refine IsHilbertSum.mk (block_orthogonal R) ?_
  rw [← eq_top_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  refine (Submodule.eq_bot_iff _).2 fun y hy => mode_complete R ?_
  have hblock : ∀ i w, ⟪y, includeBlock R i w⟫_ℂ = 0 := fun i w =>
    (Submodule.mem_orthogonal' _ _).1 hy _ ((le_iSup (fun b => LinearMap.range
      (includeBlock R b).toLinearMap) i) (show includeBlock R i w ∈ LinearMap.range
        (includeBlock R i).toLinearMap from ⟨w,rfl⟩))
  intro k x
  have he : adjoint (mode R k).toContinuousLinearMap y = 0 := by
    apply R.modelV.injective
    rw [map_zero]
    refine lp.ext (funext fun j => ext_inner_right ℂ fun w => ?_)
    rw [R.inner_modelV_apply, adjoint_inner_left, lp.coeFn_zero, Pi.zero_apply, inner_zero_left]
    exact hblock (j,k) w
  rw [inner_eq_zero_symm]
  change ⟪y, (mode R k).toContinuousLinearMap x⟫_ℂ = 0
  rw [← adjoint_inner_left, he, inner_zero_left]

def model : Space H ≃ₗᵢ[ℂ] lp (Component R) 2 := (blocks_sum R).linearIsometryEquiv

theorem model_symm_single (i : Block) (w : Component R i) :
    (model R).symm (lp.single 2 i w) = includeBlock R i w :=
  (blocks_sum R).linearIsometryEquiv_symm_apply_single w

theorem inner_model (y : Space H) (i : Block) (w : Component R i) :
    ⟪model R y i, w⟫_ℂ = ⟪y, includeBlock R i w⟫_ℂ := by
  rw [← lp.inner_single_right, ← model_symm_single, ← (model R).inner_map_map y,
    LinearIsometryEquiv.apply_symm_apply]

theorem model_apply (y : Space H) (i : Block) :
    model R y i = R.modelV (adjoint (mode R i.2).toContinuousLinearMap y) i.1 := by
  refine ext_inner_right ℂ fun w => ?_
  rw [inner_model, R.inner_modelV_apply, adjoint_inner_left]
  rfl

theorem model_mode (x : H) (k : Index) (j : ℕ) :
    model R (mode R k x) (j,k) = R.modelV x j := by
  rw [model_apply, adjoint_apply_self]

theorem model_mode_ne (x : H) {k l : Index} (h : k ≠ l) (j : ℕ) :
    model R (mode R k x) (j,l) = 0 := by
  refine ext_inner_right ℂ fun w => ?_
  rw [inner_model, inner_zero_left]
  exact mode_orthogonal R h _ _

end RieszBases.Suspension
