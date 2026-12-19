module

public import RieszBases.Toolkit.Exchange

@[expose] public section

/-!
# Polar exchange inside a closed star algebra

We work in the product of the two operator algebras. The same functional
calculus therefore applies to the two signs at once. All identities below
hold even if some of the projections are zero.
-/

open Filter Topology
open scoped CStarAlgebra NNReal

noncomputable section

namespace RieszBases.Ridge

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
/-- An invertible self-adjoint element of a norm-closed star algebra
has its inverse in that algebra. -/
theorem inverse_mem (S : StarSubalgebra ℂ A) (hS : IsClosed (S : Set A)) {a b : A}
    (ha : a ∈ S) (hs : IsSelfAdjoint a) (hab : a*b = 1) (hba : b*a = 1) : b ∈ S := by
  let u : Aˣ := ⟨a,b,hab,hba⟩
  have he : cfc (fun x : ℝ => x⁻¹) a = b := cfc_inv_id (R := ℝ) u hs
  rw [← he]
  exact cfc_mem (𝕜' := ℂ) _ ha

/-- Algebraic information about the explicitly constructed exchange. -/
structure Raw (I E F M J B : A) : Prop where
  projI : IsStarProjection I
  projE : IsStarProjection E
  projF : IsStarProjection F
  projM : IsStarProjection M
  supp : F * J * E = J
  comm : B * E = E * B
  source : B * (star J * J) = E
  target : J * B * star J = F
  inv₁ : (star J * J + 1 - E) * B = 1
  inv₂ : B * (star J * J + 1 - E) = 1
  formula : ∃ T : A,
    ((I+F)*M*(I+F)+1-(I+F))*T = 1 ∧ T*((I+F)*M*(I+F)+1-(I+F)) = 1 ∧
      J = F * (T * (I+F) * M * (I+E)) * E

namespace Raw

variable {I E F M J B : A} (p : Raw I E F M J B)

include p

omit [PartialOrder A] [StarOrderedRing A] in
theorem mem (S : StarSubalgebra ℂ A) (hS : IsClosed (S : Set A))
    (hi : I ∈ S) (he : E ∈ S) (hf : F ∈ S) (hm : M ∈ S) : J ∈ S ∧ B ∈ S := by
  obtain ⟨T,ht,ht',hj⟩ := p.formula
  have hs : IsSelfAdjoint (I+F) := p.projI.isSelfAdjoint.add p.projF.isSelfAdjoint
  have h₁ : IsSelfAdjoint ((I+F)*M*(I+F)) := by
    change star _ = _
    rw [star_mul,star_mul,hs.star_eq,p.projM.isSelfAdjoint.star_eq,mul_assoc]
  have htS : T ∈ S :=
    inverse_mem S hS (sub_mem (add_mem (mul_mem (mul_mem (add_mem hi hf) hm)
      (add_mem hi hf)) (one_mem _)) (add_mem hi hf))
      ((h₁.add (IsSelfAdjoint.one _)).sub hs) ht ht'
  have hjS : J ∈ S := by
    rw [hj]
    exact mul_mem (mul_mem hf (mul_mem (mul_mem (mul_mem htS (add_mem hi hf)) hm)
      (add_mem hi he))) he
  refine ⟨hjS, inverse_mem S hS (sub_mem (add_mem (mul_mem (star_mem hjS) hjS) (one_mem _))
    he) ?_ p.inv₁ p.inv₂⟩
  exact ((IsSelfAdjoint.star_mul_self J).add (IsSelfAdjoint.one _)).sub p.projE.isSelfAdjoint

theorem nonneg : 0 ≤ B := by
  have hn : 0 ≤ star J * J + 1 - E := by
    rw [add_sub_assoc]
    exact add_nonneg (star_mul_self_nonneg _) p.projE.one_sub_nonneg
  exact CFC.inv_nonneg_of_nonneg (⟨_,B,p.inv₁,p.inv₂⟩ : Aˣ) hn

theorem sqrt_comm : Commute (CFC.sqrt B) E := by
  rw [CFC.sqrt_eq_cfc]
  exact Commute.cfc_nnreal p.comm _

theorem polar_mem (S : StarSubalgebra ℂ A) (hS : IsClosed (S : Set A))
    (hi : I ∈ S) (he : E ∈ S) (hf : F ∈ S) (hm : M ∈ S) :
    J * CFC.sqrt B ∈ S := by
  obtain ⟨hj,hb⟩ := p.mem S hS hi he hf hm
  rw [CFC.sqrt_eq_cfc]
  exact mul_mem hj (cfc_nnreal_mem (𝕜 := ℂ) _ hb)

theorem polar_supp : F * (J * CFC.sqrt B) * E = J * CFC.sqrt B := by
  rw [← mul_assoc, mul_assoc (F * J),p.sqrt_comm.eq,← mul_assoc,p.supp]

theorem polar_target : (J * CFC.sqrt B) * star (J * CFC.sqrt B) = F := by
  have hs : star (CFC.sqrt B) = CFC.sqrt B := (CFC.sqrt_nonneg B).isSelfAdjoint.star_eq
  rw [star_mul,hs,← mul_assoc,mul_assoc J,CFC.sqrt_mul_sqrt_self B p.nonneg,p.target]

theorem polar_source : star (J * CFC.sqrt B) * (J * CFC.sqrt B) = E := by
  have hs : star (CFC.sqrt B) = CFC.sqrt B := (CFC.sqrt_nonneg B).isSelfAdjoint.star_eq
  have hb : Commute B (star J * J) := by
    have hc : Commute B (star J * J + 1 - E) := p.inv₂.trans p.inv₁.symm
    have he : Commute B E := p.comm
    have ht := (hc.add_right he).sub_right (Commute.one_right B)
    rwa [sub_add_cancel,add_sub_cancel_right] at ht
  have hq : Commute (CFC.sqrt B) (star J * J) := by
    rw [CFC.sqrt_eq_cfc]
    exact hb.cfc_nnreal _
  calc
    _ = CFC.sqrt B * (star J * J) * CFC.sqrt B := by
      rw [star_mul,hs]; simp only [mul_assoc]
    _ = _ := by
      rw [mul_assoc, ← hq.eq, ← mul_assoc, CFC.sqrt_mul_sqrt_self B p.nonneg,p.source]

end Raw

end RieszBases.Ridge
