module

public import RieszBases.Sufficiency.Criterion.Late

@[expose] public section

/-!
# The analytic folding criterion

All coordinate changes are fixed before the perturbation. V is the
sampling synthesis isomorphism and W is the inverse of the physical
coordinate map. In these coordinates the zero order term is the first
projection and the derivative of grade j is the identity on that grade.
-/
open Set MeasureTheory Filter
open scoped ENNReal ComplexConjugate

noncomputable section
namespace RieszBases.Criterion

open Multiscale

variable {d N J : ℕ} {P A Z : Set (Space d)}

namespace Stage.Samples
variable {M : Stage N P A Z J} (F : M.Samples) [DecidableEq F.picks]

theorem diagonal {V : CoeffSpace F.picks ≃L[ℂ] M.G}
    {j : Fin J} {w : F.picks → Space d} {B : M.G →L[ℂ] M.G}
    (hv : F.Base V) (hw : F.MatchesTarget j w) (hb : F.Linearized V j w B) :
    M.block j.succ * B = M.block j.succ := by
  refine eq_of_columns V M.physicalEquiv.symm fun p => ?_
  have h : (M.block j.succ * B) (V (coeffUnit p)) = M.block j.succ (V (coeffUnit p)) := by
    change M.block j.succ (B (V (coeffUnit p))) = _
    apply Lp.ext
    filter_upwards [M.block_apply j.succ (B (V (coeffUnit p))),
      M.block_apply j.succ (V (coeffUnit p)),F.linearized_model hb p,hv p]
      with z h h' h₁ h₂
    rw [h,h',h₁,h₂]
    split_ifs with he
    · rcases z with ⟨y,⟨m|⟨k,s,m⟩,hr⟩⟩
      · exact (Fin.succ_ne_zero j he.symm).elim
      · have hk : k = j := Fin.succ_injective _ he
        subst k
        exact F.derivative_same p j _ (hw p) y s m
    · rfl
  rw [h]

theorem triangular {V : CoeffSpace F.picks ≃L[ℂ] M.G}
    {w : Fin J → F.picks → Space d} {B : Fin J → M.G →L[ℂ] M.G}
    (hv : F.Base V) (hw : ∀ j, F.MatchesTarget j (w j))
    (hb : ∀ j, F.Linearized V j (w j) (B j)) :
    Triangular M.block (Fin.cons (M.block 0) B) := by
  refine ⟨M.block_total,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simp [M.block_mul]
    | succ j => simp [F.diagonal hv (hw j) (hb j),M.block_mul]
  · intro k j i hjk hji hne
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,M.block_mul]
      split_ifs with hk
      · subst k
        rw [M.block_mul,ite_eq_right ((hne.resolve_left (not_not.mpr rfl)).symm)]
      · rw [zero_mul]
    | succ j =>
      rw [Fin.cons_succ]
      rcases hjk.eq_or_lt with hk | hk
      · subst k
        rw [F.diagonal hv (hw j) (hb j),M.block_mul,
          ite_eq_right ((hne.resolve_left (not_not.mpr rfl)).symm)]
      ext g : 1
      have hx : ∀ᵐ z ∂M.modelMeasure, grade z.2.val ≤ j.castSucc → M.block i g z = 0 := by
        filter_upwards [M.block_apply i g] with z hz h
        have hn : grade z.2.val ≠ i := ne_of_lt
          (h.trans_lt (Fin.castSucc_lt_succ.trans_le hji))
        rw [hz,ite_eq_right hn]
      have hzero := F.late_zero hv (hw j) (hb j) _ hx
      change M.block k (B j (M.block i g)) = (0 : M.G)
      apply Lp.ext
      filter_upwards [M.block_apply k (B j (M.block i g)),hzero,
        Lp.coeFn_zero ℂ 2 M.modelMeasure] with z hz h₀ h₁
      rw [hz,h₁]
      split_ifs with he
      · exact h₀ (he.symm ▸ hk)
      · rfl

include F in
theorem folded : Nonempty (FoldedSystem P) := by
  obtain ⟨V,hV⟩ := synthesis_equiv F.basis
  have hv : F.Base V := hV
  obtain ⟨w,hw,he⟩ := F.displacements
  choose B hB using fun j => F.linearized_exists hv j (w j) (hw j)
  refine ⟨{
    I := F.picks
    G := M.G
    V := V
    W := M.physicalEquiv.symm
    J := J
    P := M.block
    B := Fin.cons (M.block 0) B
    blocks := F.triangular hv he hB
    ξ := F.ξ
    v := w
    bounded := hw
    base := ?_
    deriv := ?_ }⟩
  · intro p
    rw [Fin.cons_zero]
    exact F.base_physical hv p
  · intro j p
    rw [Fin.cons_succ]
    exact hB j p

end Stage.Samples

theorem Stage.folded (M : Stage N P A Z J) : Nonempty (FoldedSystem P) := by
  classical
  obtain ⟨F⟩ := M.samples
  exact F.folded

theorem Stage.admits (M : Stage N P A Z J) : AdmitsRieszBasisOfExponentials P := by
  obtain ⟨D⟩ := M.folded
  exact D.admits M.compact

end RieszBases.Criterion
