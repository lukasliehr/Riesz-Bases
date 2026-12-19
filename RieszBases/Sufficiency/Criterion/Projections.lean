module

public import RieszBases.Sufficiency.Criterion.Inverse
public import RieszBases.Sufficiency.Criterion.Columns
public import RieszBases.Sufficiency.Criterion.Synthesis

@[expose] public section

/-!
# Projections to the grades and derivative operators
-/
open Set MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section
namespace RieszBases.Criterion.Stage

open Multiscale

variable {d N J : ℕ} {P A Z : Set (Space d)} (M : Stage N P A Z J)

def block (j : Fin (J+1)) : M.G →L[ℂ] M.G :=
  mulL2 _ (fun z => if grade z.2.val = j then 1 else 0)
    ((measurable_of_countable (fun r : M.allRows => if grade r.val = j then (1:ℂ) else 0)).comp
      measurable_snd) 1 (fun _ => by split <;> simp)

theorem block_apply (j : Fin (J+1)) (g : M.G) :
    M.block j g =ᵐ[M.modelMeasure] fun z => if grade z.2.val = j then g z else 0 := by
  refine (coeFn_mulL2 _ _ _ _ _ g).trans (Eventually.of_forall fun z => ?_)
  simp [ite_mul]

theorem block_total : ∑ j, M.block j = 1 := by
  ext g : 1
  apply Lp.ext
  rw [sum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => M.block j g),
    ae_all_iff.mpr (fun j => M.block_apply j g)] with z hz h
  rw [hz]; simp [h]

theorem block_mul (i j : Fin (J+1)) :
    M.block i * M.block j = if i = j then M.block i else 0 := by
  ext g : 1
  apply Lp.ext
  change M.block i (M.block j g) =ᵐ[M.modelMeasure] _
  filter_upwards [M.block_apply i (M.block j g), M.block_apply j g,
    Lp.coeFn_zero ℂ 2 M.modelMeasure] with z h h' hz
  split_ifs with he
  · subst j
    rw [h,h']; split <;> rfl
  · rw [h,h',zero_apply,hz]
    split_ifs with h₁ h₂
    · exact (he (h₁.symm.trans h₂)).elim
    all_goals rfl

theorem back_of_column (f : Physical P) (u : Space d → ℂ)
    (hu : f =ᵐ[volume.restrict P] u) :
    M.back f =ᵐ[M.modelMeasure] fun z => M.transform u z.1 z.2.val := by
  apply M.ae_model_iff.mpr
  filter_upwards [M.back_apply f,M.transfer_ae hu] with y hy h hyc r hr
  rw [hy hyc r hr]
  exact Finset.sum_congr rfl fun n hn => congrArg (fun c => conj ((M.terms r.val).coeff n) * c)
    (h _ hr n hn)

namespace Samples
variable {M} (F : M.Samples) [DecidableEq F.picks]

def Base (V : CoeffSpace F.picks ≃L[ℂ] M.G) :=
  ∀ p, V (coeffUnit p) =ᵐ[M.modelMeasure] F.column p

theorem base_physical {V : CoeffSpace F.picks ≃L[ℂ] M.G} (h : F.Base V) (p : F.picks) :
    M.physicalEquiv.symm (M.block 0 (V (coeffUnit p))) =ᵐ[volume.restrict P] e (F.ξ p) := by
  have : IsFiniteMeasure (volume.restrict P) :=
    isFiniteMeasure_restrict.mpr M.compact.measure_lt_top.ne
  let f := (memLp_e (volume.restrict P) (F.ξ p)).toLp _
  have he : f =ᵐ[volume.restrict P] e (F.ξ p) := MemLp.coeFn_toLp _
  have h' : M.physicalEquiv f = M.block 0 (V (coeffUnit p)) := by
    refine Lp.ext ?_
    filter_upwards [M.back_of_column f _ he,M.block_apply 0 (V (coeffUnit p)),h p]
      with z h₁ h₂ h₃
    change M.back f z = _
    rw [h₁,h₂,h₃]
    exact F.base_value p z.1 z.2
  rw [← h',M.physicalEquiv.symm_apply_apply]
  exact he

def Linearized (V : CoeffSpace F.picks ≃L[ℂ] M.G) (_j : Fin J)
    (w : F.picks → Space d) (B : M.G →L[ℂ] M.G) : Prop :=
  ∀ p, M.physicalEquiv.symm (B (V (coeffUnit p))) =ᵐ[volume.restrict P]
    fun x => phase (w p) x * e (F.ξ p) x

theorem linearized_exists {V : CoeffSpace F.picks ≃L[ℂ] M.G} (h : F.Base V)
    (j : Fin J) (w : F.picks → Space d) (hw : ∃ C : ℝ, 0 < C ∧ ∀ p, ‖w p‖ ≤ C) :
    ∃ B, F.Linearized V j w B := by
  obtain ⟨C,hC,hb⟩ := hw
  obtain ⟨L,hL⟩ := direction M.compact V M.physicalEquiv.symm w hC hb
  refine ⟨L (M.block 0),fun p => (hL p _).trans ?_⟩
  filter_upwards [F.base_physical h p] with x hx
  rw [hx]

theorem linearized_model {V : CoeffSpace F.picks ≃L[ℂ] M.G} {j : Fin J}
    {w : F.picks → Space d} {B : M.G →L[ℂ] M.G} (h : F.Linearized V j w B)
    (p : F.picks) :
    B (V (coeffUnit p)) =ᵐ[M.modelMeasure] fun z =>
      M.transform (fun x => phase (w p) x * e (F.ξ p) x) z.1 z.2.val := by
  have he := M.back_of_column _ _ (h p)
  rw [show M.back (M.physicalEquiv.symm (B (V (coeffUnit p)))) = _ from
    M.physicalEquiv.apply_symm_apply _] at he
  exact he

end Samples
end RieszBases.Criterion.Stage
