module

public import RieszBases.Sufficiency.Relations.Coefficients
public import RieszBases.Sufficiency.Relations.TangentSpace
public import RieszBases.Sufficiency.Criterion.Patch

@[expose] public section

/-!
# Laurent evaluation and its differential on the frequency space

Evaluation at x is a ring homomorphism, and differentiation along v is
evaluation of the Euler derivation weighted by m ↦ ⟪v,m⟫ followed by
multiplication by -2πi/N. This uses exactly the normalization of the
folding criterion.
-/

open Filter Topology AddMonoidAlgebra
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Relations

open Criterion

variable {d : ℕ}

def latticeMap (N : ℕ) : Index d →+ Space d where
  toFun := scaled N
  map_zero' := by ext i; simp [scaled,intVec]
  map_add' m n := by ext i; simp [scaled,intVec,mul_add]

theorem scaled_neg (N : ℕ) (m : Index d) : scaled N (-m) = -scaled N m :=
  map_neg (latticeMap N) _

def character (N : ℕ) (x : Space d) : Multiplicative (Index d) →* ℂ where
  toFun k := conj (e (scaled N k.toAdd) x)
  map_one' := by
    change conj (e (scaled N (0 : Index d)) x) = 1
    rw [show scaled N (0 : Index d) = 0 from (latticeMap N).map_zero,e_zero_left,map_one]
  map_mul' m n := by
    change conj (e (scaled N (m.toAdd + n.toAdd)) x) = _
    rw [show scaled N (m.toAdd + n.toAdd) = scaled N m.toAdd + scaled N n.toAdd from
      (latticeMap N).map_add _ _, e_add_left,map_mul]

def evalRing (N : ℕ) (x : Space d) : Poly d →+* ℂ :=
  (AddMonoidAlgebra.lift ℂ ℂ _ (character N x)).toRingHom

theorem evalRing_apply (N : ℕ) (x : Space d) (p : Poly d) :
    evalRing N x p = Criterion.eval N p x := rfl

theorem evalRing_single (N : ℕ) (x : Space d) (i : Index d) (z : ℂ) :
    evalRing N x (single i z) = z * conj (e (scaled N i) x) :=
  AddMonoidAlgebra.lift_single _ _ _

theorem evalRing_zero (N : ℕ) (p : Poly d) : evalRing N 0 p = aug p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single i c => rw [evalRing_single,aug_single,e_zero_right,map_one,mul_one]

def phaseL (v : Space d) : Space d →L[ℝ] ℂ :=
  (2 * Real.pi * Complex.I) • Complex.ofRealCLM.comp (innerSL ℝ v)

theorem phaseL_apply (v x : Space d) : phaseL v x = Multiscale.phase v x := rfl

def symbolDeriv (N : ℕ) (p : Poly d) (x : Space d) : Space d →L[ℝ] ℂ :=
  ∑ m ∈ p.coeff.support, p.coeff m •
    (Complex.conjCLE.toContinuousLinearMap.comp (e (scaled N m) x • phaseL (scaled N m)))

theorem symbolDeriv_apply (N : ℕ) (p : Poly d) (x v : Space d) :
    symbolDeriv N p x v = Criterion.derivative N p x v := by
  unfold symbolDeriv Criterion.derivative
  rw [sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply,smul_eq_mul,phaseL_apply]
  rw [mul_comm (e _ _),Multiscale.phase, Multiscale.phase,real_inner_comm]

theorem evalRing_deriv (N : ℕ) (p : Poly d) (x : Space d) :
    HasStrictFDerivAt (fun y => evalRing N y p) (symbolDeriv N p x) x := by
  change HasStrictFDerivAt (fun y => ∑ m ∈ p.coeff.support,
    p.coeff m * conj (e (scaled N m) y)) _ _
  unfold symbolDeriv
  apply HasStrictFDerivAt.fun_sum
  intro i _
  exact ((Complex.conjCLE.toContinuousLinearMap.hasStrictFDerivAt).comp x
    (phaseL (scaled N i)).hasStrictFDerivAt.cexp).const_mul _

theorem continuous_evalRing (N : ℕ) (p : Poly d) :
    Continuous (fun x => evalRing N x p) :=
  continuous_iff_continuousAt.mpr fun x => (evalRing_deriv N p x).continuousAt

/-- Scalar multiplying an Euler derivative. -/
def factor (N : ℕ) : ℂ := conj (2 * Real.pi * Complex.I) * (N : ℂ)⁻¹

theorem factor_ne_zero {N : ℕ} (hN : 0 < N) : factor N ≠ 0 := by
  simp [factor,Real.pi_ne_zero,hN.ne']

/-- A real direction representing a complex additive weight on lattice
exponents. -/
def Represents (w : Index d →+ ℂ) (v : Space d) : Prop :=
  ∀ m, w m = (⟪v, intVec m⟫_ℝ : ℂ)

theorem represents_coord (i : Fin d) :
    Represents (coordW ℂ i) (EuclideanSpace.single i 1) := by
  intro m
  simp [EuclideanSpace.inner_single_left,intVec]

theorem Represents.euler_derivative {w : Index d →+ ℂ} {v : Space d} (hw : Represents w v)
    (N : ℕ) (x : Space d) (p : Poly d) :
    symbolDeriv N p x v = factor N * evalRing N x (euler w p) := by
  rw [symbolDeriv_apply,evalRing_apply,Criterion.derivative,Criterion.eval]
  have hs : (euler w p).coeff.support ⊆ p.coeff.support := by
    intro m hm
    rw [Finsupp.mem_support_iff,euler_apply] at hm
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hm)
  rw [Finset.sum_subset hs (fun i _ h => by rw [Finsupp.notMem_support_iff.mp h,zero_mul]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [euler_apply,hw,Multiscale.phase,scaled,real_inner_smul_right,factor]
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast,map_inv₀,Complex.conj_natCast]
  ring

end RieszBases.Relations
