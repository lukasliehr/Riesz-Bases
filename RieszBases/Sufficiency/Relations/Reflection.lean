module

public import RieszBases.Sufficiency.Relations.FourierJet

@[expose] public section

/-!
# Real directions for the two conjugate Laurent polynomials
-/

open Filter Topology AddMonoidAlgebra
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Relations

open Criterion

variable {F I : Type} [Field F] [CharZero F] [Algebra F ℂ] [Fintype I] {d : ℕ}

theorem aug_extend (p : Laurent F (Fin d)) : aug (extendCoeffs ℂ p) = algebraMap F ℂ (aug p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | single i c => simp [extendCoeffs]

theorem extend_coordW (F : Type) [Field F] [CharZero F] [Algebra F ℂ] (i : Fin d) :
    extendWeight ℂ (coordW F i) = coordW ℂ i := by
  refine AddMonoidHom.ext fun m => ?_
  change algebraMap F ℂ ((m i : ℤ) : F) = ((m i : ℤ) : ℂ)
  rw [map_intCast]

variable (S : System F (Fin d) I)

def System.P : Poly d := extendCoeffs ℂ S.p

def System.Q : Poly d := extendCoeffs ℂ S.q

def System.W : Space d := WithLp.toLp 2 fun i => (algebraMap F ℂ (S.α (S.σ i)) +
  algebraMap F ℂ (S.β (S.τ i))).re

omit [Fintype I] in
theorem System.represents_w (hs : Reflected S) : Represents (extendWeight ℂ S.w) S.W := by
  intro m
  change algebraMap F ℂ (∑ i, (m i : F) * (S.α (S.σ i) + S.β (S.τ i))) = _
  rw [map_sum, PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hs (S.σ i) (S.τ i) (by rw [S.plus,S.minus])
  have he : (S.W i : ℂ) = algebraMap F ℂ (S.α (S.σ i)) + algebraMap F ℂ (S.β (S.τ i)) := by
    exact (Complex.conj_eq_iff_re (z := algebraMap F ℂ (S.α (S.σ i)) +
      algebraMap F ℂ (S.β (S.τ i)))).mp (by rw [map_add,h,Complex.conj_conj,add_comm])
  rw [map_mul,map_add,map_intCast,RCLike.inner_apply,starRingEnd_apply,star_trivial,
    Complex.ofReal_mul,he]
  simp [intVec]

theorem eval_poly (α : I → F) (v : I → Index d) (N : ℕ) (x : Space d) :
    evalRing N x (extendCoeffs ℂ (poly α v)) =
      ∑ i, algebraMap F ℂ (α i) * (conj (e (scaled N (v i)) x) - 1) := by
  rw [poly_eq,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub,map_sub,extendCoeffs,mapRingHom_single,mapRingHom_single,evalRing_single,
    evalRing_single,show scaled N (0 : Index d) = 0 from (latticeMap N).map_zero,
    e_zero_left,map_one,mul_sub]

theorem System.eval_conj (hs : Reflected S) (hneg : ∀ i, ∃ j, S.v j = -S.v i)
    (N : ℕ) (x : Space d) : evalRing N x S.Q = conj (evalRing N x S.P) := by
  classical
  choose ρ hρ using hneg
  have hi : Function.Involutive ρ := by
    intro i
    exact S.inj (by rw [hρ,hρ,neg_neg])
  let g : I ≃ I := ⟨ρ,ρ,hi,hi⟩
  rw [System.Q,System.q,System.P,System.p,eval_poly,eval_poly,map_sum]
  rw [← Equiv.sum_comp g]
  refine Finset.sum_congr rfl fun i _ => ?_
  change algebraMap F ℂ (S.β (ρ i)) * (conj (e (scaled N (S.v (ρ i))) x) - 1) = _
  rw [hs _ _ (hρ i),hρ,scaled_neg,← conj_e,map_mul,map_sub,map_one]

theorem System.derivative_conj (hs : Reflected S) (hneg : ∀ i, ∃ j, S.v j = -S.v i)
    (N : ℕ) (x v : Space d) :
    symbolDeriv N S.Q x v = conj (symbolDeriv N S.P x v) := by
  have h := Complex.conjCLE.toContinuousLinearMap.hasStrictFDerivAt.comp x
    (evalRing_deriv N S.P x)
  have he : (fun y => Complex.conjCLE.toContinuousLinearMap (evalRing N y S.P)) =
      (fun y => evalRing N y S.Q) := funext fun y => (S.eval_conj hs hneg N y).symm
  rw [he] at h
  have hh := (evalRing_deriv N S.Q x).hasFDerivAt.unique h.hasFDerivAt
  rw [hh]
  rfl

end RieszBases.Relations
