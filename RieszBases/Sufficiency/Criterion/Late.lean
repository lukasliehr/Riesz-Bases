module

public import RieszBases.Sufficiency.Criterion.Projections

@[expose] public section

/-!
# Vanishing of the strictly later rows

Approximate a vector by finite sums of model columns. After taking
a common subsequence both the input and derivative images converge
pointwise almost everywhere. At each base point, convergence to zero
on earlier rows propagates by linearity to their entire span.
-/
open Set MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section
namespace RieszBases.Criterion

open Multiscale

theorem finite_columns_approx {X I : Type*} [MeasurableSpace X] {μ : Measure X}
    [DecidableEq I] [Countable I]
    (V : CoeffSpace I ≃L[ℂ] Lp ℂ 2 μ) (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (x : Lp ℂ 2 μ) :
    ∃ (a : I → ℂ) (s : ℕ → Finset I), ∀ᵐ z ∂μ,
      Tendsto (fun n => ∑ i ∈ s n, a i * V (coeffUnit i) z) atTop (𝓝 (x z)) ∧
      Tendsto (fun n => ∑ i ∈ s n, a i * B (V (coeffUnit i)) z) atTop (𝓝 (B x z)) := by
  let c := V.symm x
  have hh : HasSum (fun i => c i • V (coeffUnit i)) x := by
    have h := (lp.hasSum_single (p := 2) (by norm_num) c).mapL V.toContinuousLinearMap
    rw [show V.toContinuousLinearMap c = x from V.apply_symm_apply x] at h
    refine h.congr_fun fun i => ?_
    have he : (lp.single 2 i (c i) : CoeffSpace I) = c i • coeffUnit i := by
      rw [coeffUnit,← lp.single_smul,smul_eq_mul,mul_one]
    rw [he,map_smul]
    rfl
  obtain ⟨s,hs,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hh).exists_seq_tendsto_ae'
  have hb := (hh.mapL B).comp hs
  obtain ⟨t,ht,ht'⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  have he (f : I → Lp ℂ 2 μ) (n : ℕ) :
      ∀ᵐ z ∂μ, (∑ i ∈ s (t n), c i • f i : Lp ℂ 2 μ) z =
        ∑ i ∈ s (t n), c i * f i z := by
    filter_upwards [Lp.coeFn_fun_finsetSum (s (t n)) (fun i => c i • f i),
      ae_all_iff.mpr fun i => Lp.coeFn_smul (c i) (f i)] with z hz h
    rw [hz]; simp [h]
  refine ⟨c,s ∘ t,?_⟩
  filter_upwards [ha,ht',ae_all_iff.mpr (he (fun i => V (coeffUnit i))),
    ae_all_iff.mpr (he (fun i => B (V (coeffUnit i))))] with z h₁ h₂ h₃ h₄
  refine ⟨(h₁.comp ht.tendsto_atTop).congr' (Eventually.of_forall h₃),?_⟩
  exact h₂.congr' (Eventually.of_forall fun n => by simpa [map_smul] using h₄ n)


namespace Stage.Samples

variable {d N J : ℕ} {P A Z : Set (Space d)} {M : Stage N P A Z J}
    (F : M.Samples) [DecidableEq F.picks]

def MatchesTarget (j : Fin J) (w : F.picks → Space d) :=
  ∀ p, derivative N M.patch.p (F.s p.val.1) (w p) = F.target j p ∧
    derivative N M.patch.q (F.s p.val.1) (w p) = conj (F.target j p)

omit [DecidableEq F.picks] in
theorem span_limit {y : Space d} {j : Fin J} {a : F.picks → ℂ} {s : ℕ → Finset F.picks}
    (h : ∀ r ∈ M.steps.active M.patch y, grade r ≤ j.castSucc →
      Tendsto (fun n => ∑ p ∈ s n, a p * F.evaluateAt p y (M.steps.value M.patch r))
        atTop (𝓝 0)) :
    ∀ v ∈ M.steps.previous M.patch j.castSucc y,
      Tendsto (fun n => ∑ p ∈ s n, a p * F.evaluateAt p y v) atTop (𝓝 0) := by
  rw [Steps.previous_span]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r,⟨hr,hj⟩,rfl⟩ := hv
    exact h r hr hj
  | zero => simp [evaluateAt]
  | add v u _ _ h₁ h₂ =>
    simpa only [evaluateAt,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib,add_zero]
      using h₁.add h₂
  | smul c v _ h₁ =>
    have he (p : F.picks) :
        a p * F.evaluateAt p y (c • v) = conj c * (a p * F.evaluateAt p y v) := by
      simp only [evaluateAt,Pi.smul_apply,smul_eq_mul,map_mul]
      ring
    simp_rw [he,← Finset.mul_sum]
    simpa using h₁.const_mul (conj c)


theorem late_zero {V : CoeffSpace F.picks ≃L[ℂ] M.G}
    {j : Fin J} {w : F.picks → Space d} {B : M.G →L[ℂ] M.G}
    (hv : F.Base V) (hw : F.MatchesTarget j w) (hb : F.Linearized V j w B)
    (x : M.G) (hx : ∀ᵐ z ∂M.modelMeasure, grade z.2.val ≤ j.castSucc → x z = 0) :
    ∀ᵐ z ∂M.modelMeasure, j.succ < grade z.2.val → B x z = 0 := by
  obtain ⟨a,s,h⟩ := finite_columns_approx V B x
  have h₀ : ∀ᵐ y ∂volume, y ∈ cube N d →
      ∀ v ∈ M.steps.previous M.patch j.castSucc y,
        Tendsto (fun n => ∑ p ∈ s n, a p * F.evaluateAt p y v) atTop (𝓝 0) := by
    filter_upwards [M.ae_model_iff.mp h,M.ae_model_iff.mp hx,
        M.ae_model_iff.mp (ae_all_iff.mpr hv)] with y hy hx hv hcy
    refine F.span_limit fun r hr hj => ?_
    let u : M.allRows := ⟨r,M.row_mem hcy hr⟩
    have hh := (hy hcy u hr).1
    rw [hx hcy u hr hj] at hh
    simp_rw [fun p => hv hcy u hr p] at hh
    exact hh
  have h₁ := h₀.and ((ae_restrict_iff' measurable_cube).mp (M.adm.remains j))
  let shift := fun p : Row d J × Bool × Index d =>
    M.offset p.1 + signed p.2.1 (M.steps.t j) - scaled N p.2.2
  apply M.ae_model_iff.mpr
  filter_upwards [M.ae_model_iff.mp h,M.ae_model_iff.mp
      (ae_all_iff.mpr (F.linearized_model hb)),ae_add_countable shift h₁]
    with y hy hb he hcy r hr hj
  have hu := (hy hcy r hr).2
  have hder := hb hcy r hr
  rcases r with ⟨m|⟨k,t,m⟩,hm⟩
  · exact (Fin.not_lt_zero _ hj).elim
  let r : Row d J := .inr (k,t,m)
  let a₀ := y + M.offset r
  let b₀ := M.move j t a₀
  let z := reduce N b₀
  let l := address N b₀
  have hcz : z ∈ cube N d := reduce_mem M.pos _
  have hzl : z + scaled N l = M.move j t a₀ := restore _ _
  have eq : y + shift (r,t,l) = z := by
    change y + (M.offset r + signed t (M.steps.t j) - scaled N l) =
      y + M.offset r + signed t (M.steps.t j) - scaled N l
    abel
  have hz := he (r,t,l)
  rw [eq] at hz
  have hk : j.succ ≤ k.castSucc := by
    change j.val + 1 < k.val + 1 at hj
    exact Nat.le_of_lt_succ hj
  have hx : M.steps.undo N j z (t,l) ∈ M.steps.U j.succ := by
    rw [M.undo_move _ _ _ _ _ hzl,show a₀ = _ from M.point_undo y k t m,signed_involutive]
    exact M.adm.nested hk (show M.steps.undo N k y (t,m) ∈ M.steps.layer k from hr).1
  have hlim := hz.1 hcz _ (hz.2 hcz (t,l) hx)
  apply tendsto_nhds_unique hu
  refine hlim.congr' (Eventually.of_forall fun n => Finset.sum_congr rfl fun p _ => ?_)
  rw [hder p]
  exact congrArg (a p * ·) (F.derivative_value p j _ (hw p) y k t m z l hzl).symm

end Stage.Samples
end RieszBases.Criterion
