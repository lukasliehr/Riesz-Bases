module

public import RieszBases.Toolkit.ProjectionLift

@[expose] public section

/-!
# Comparing projections transported by different embeddings

The lattice space embeds by the constant mode and by the mode containing the
spectral phase. It suffices that the two embeddings are close on the selected
lattice band and that their cross term preserves the band and its orthogonal
complement.
-/

open scoped InnerProductSpace
open ContinuousLinearMap

namespace RieszBases.Suspension

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace H] [CompleteSpace G]
  (V I : H →ₗᵢ[ℂ] G) {P M : H →L[ℂ] H}

noncomputable def lift (M : H →L[ℂ] H) : G →L[ℂ] G :=
  V.toContinuousLinearMap ∘L M ∘L adjoint V.toContinuousLinearMap

theorem lift_apply (M : H →L[ℂ] H) (y : G) :
    lift V M y = V (M (adjoint V.toContinuousLinearMap y)) := rfl

theorem adjoint_apply_self (x : H) : adjoint V.toContinuousLinearMap (V x) = x :=
  congrArg (fun A : H →L[ℂ] H => A x) V.adjoint_comp_self

theorem isStarProjection_lift (hM : IsStarProjection M) : IsStarProjection (lift V M) where
  isIdempotentElem := by
    refine ContinuousLinearMap.ext fun y => ?_
    change lift V M (lift V M y) = lift V M y
    rw [lift_apply, lift_apply, adjoint_apply_self, Kato.apply_apply hM]
  isSelfAdjoint := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y => ?_
    change ⟪V.toContinuousLinearMap (M _), y⟫_ℂ = ⟪x, V.toContinuousLinearMap (M _)⟫_ℂ
    rw [← adjoint_inner_right, ← adjoint_inner_left V.toContinuousLinearMap _ x, Kato.inner_apply_left hM]
    rfl

theorem adjoint_contract (y : G) : ‖adjoint V.toContinuousLinearMap y‖ ≤ ‖y‖ := by
  refine ((adjoint V.toContinuousLinearMap).le_of_opNorm_le ?_ y).trans_eq (one_mul _)
  rw [adjoint.norm_map]
  exact V.norm_toContinuousLinearMap_le

theorem adjoint_lower_bound (x : H) (h : ‖I x - V x‖ ≤ 3 / 4 * ‖x‖) :
    1 / 4 * ‖x‖ ≤ ‖adjoint V.toContinuousLinearMap (I x)‖ := by
  have h₁ := (adjoint_contract V (I x - V x)).trans h
  rw [map_sub, adjoint_apply_self] at h₁
  linarith [norm_sub_norm_le x (adjoint V.toContinuousLinearMap (I x)),
    norm_sub_rev x (adjoint V.toContinuousLinearMap (I x))]

theorem intertwinement (hP : IsStarProjection P)
    (hcross : ∀ x y, ⟪V (P x), I y⟫_ℂ = ⟪V x, I (P y)⟫_ℂ) (y : H) :
    P (adjoint V.toContinuousLinearMap (I y)) = adjoint V.toContinuousLinearMap (I (P y)) := by
  refine ext_inner_left ℂ fun x => ?_
  rw [← Kato.inner_apply_left hP, adjoint_inner_right, adjoint_inner_right]
  exact hcross x y

theorem norm_lift_sub_lift_le (hP : IsStarProjection P) (hM : IsStarProjection M)
    {γ : ℝ} (hγ : γ < 1) (hgap : ‖P - M‖ ≤ γ)
    (hcross : ∀ x y, ⟪V (P x), I y⟫_ℂ = ⟪V x, I (P y)⟫_ℂ)
    (hclose : ∀ x, P x = x → ‖I x - V x‖ ≤ 3 / 4 * ‖x‖) :
    ‖lift I P - lift V M‖ ≤ Real.sqrt (1 - (1 / 4 * (1 - γ))^2) ∧
      Real.sqrt (1 - (1 / 4 * (1 - γ))^2) < 1 := by
  have hcross' : ∀ x y, ⟪I (P x), V y⟫_ℂ = ⟪I x, V (P y)⟫_ℂ := by
    intro x y
    rw [← inner_conj_symm, ← hcross y x, inner_conj_symm]
  refine Kato.lift_gap hM (isStarProjection_lift I hP) (isStarProjection_lift V hM)
    V (adjoint V.toContinuousLinearMap) (fun _ => rfl) hγ hgap (by norm_num) ?_ ?_
  · intro x
    rw [lift_apply, I.norm_map, intertwinement I V hP hcross']
    exact adjoint_lower_bound I V _ ((norm_sub_rev _ _).le.trans
      (hclose _ (Kato.apply_apply hP _)))
  · intro y hy
    let x := P (adjoint I.toContinuousLinearMap y)
    have hx : P x = x := Kato.apply_apply hP _
    have hxy : I x = y := hy
    rw [← hxy, intertwinement V I hP hcross, hx, I.norm_map]
    exact ⟨rfl, adjoint_lower_bound V I _ (hclose x hx)⟩

end RieszBases.Suspension
