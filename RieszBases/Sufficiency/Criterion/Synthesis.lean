module

public import RieszBases.Sufficiency.Criterion.Model
public import RieszBases.Toolkit.Families

@[expose] public section

/-!
# The synthesis coordinate map

An L² Riesz family gives a continuous linear equivalence taking
coordinate units to that family. The proof uses the adjoint of the
bounded analysis operator, then takes limits of coordinate sums.
-/
open Set MeasureTheory Filter Topology Submodule
open scoped ENNReal NNReal InnerProductSpace

noncomputable section
namespace RieszBases.Criterion

theorem synthesis_equiv {X I : Type*} [MeasurableSpace X] [DecidableEq I]
    {μ : Measure X} {f : I → X → ℂ} (h : IsRieszFamily μ f) :
    ∃ V : CoeffSpace I ≃L[ℂ] Lp ℂ 2 μ, ∀ i, V (coeffUnit i) =ᵐ[μ] f i := by
  obtain ⟨_,E,hE,hd,A,B,hA,hAB,hb⟩ :=
    (isRieszBasisLp_iff_isRieszFamily _ _).mpr h
  have hB := hA.le.trans hAB
  have hu : UpperRiesz E B := fun s a => (hb s a).2
  let T := ContinuousLinearMap.adjoint (analysis E hB hu)
  have he (i : I) : T (coeffUnit i) = E i := by
    refine ext_inner_right ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left,coeffUnit,lp.inner_single_left]
    simp [analysis_apply,RCLike.inner_apply]
  have hl (x : CoeffSpace I) : A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    have hc : IsClosed {z | A * ‖z‖ ^ 2 ≤ ‖T z‖ ^ 2} := isClosed_le (by fun_prop) (by fun_prop)
    apply hc.mem_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) x)
    refine Eventually.of_forall fun s => ?_
    have eq (i : I) : (lp.single 2 i (x i) : CoeffSpace I) = x i • coeffUnit i := by
      rw [coeffUnit,← lp.single_smul,smul_eq_mul,mul_one]
    simp only [Set.mem_ofPred,eq,coeffUnit_norm_sq,map_sum,map_smul,he]
    exact (hb s x).1
  have ha : AntilipschitzWith ⟨(Real.sqrt A)⁻¹,by positivity⟩ T := by
    refine T.antilipschitz_of_bound fun x => ?_
    change ‖x‖ ≤ (Real.sqrt A)⁻¹ * ‖T x‖
    rw [le_inv_mul_iff₀ (by positivity)]
    apply (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp
    rw [mul_pow,Real.sq_sqrt hA.le]
    exact hl x
  have hc : IsClosed (T.range : Set (Lp ℂ 2 μ)) := ha.isClosed_range T.uniformContinuous
  have hs : span ℂ (Set.range E) ≤ T.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,he i⟩
  have hr : T.range = ⊤ := by
    refine eq_top_iff.mpr fun x _ => hc.closure_subset_iff.mpr hs ?_
    rw [hd.closure_eq]
    exact Set.mem_univ _
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr ha.injective) hr,
    fun i => (he i).symm ▸ hE i⟩

end RieszBases.Criterion
