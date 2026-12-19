module

public import RieszBases.Sufficiency.Relations.Reflection

@[expose] public section

/-!
# The regular zero locus supplies the sampling patch

Stability of vanishing under a single determinant differential replaces
the construction of an analytic graph and its field of germs. Its jets
at zero detect the full relation ideal, even after scalar extension.
-/

open Filter Topology AddMonoidAlgebra
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Relations

open Criterion

variable {F I : Type} [Field F] [CharZero F] [Algebra F ℂ] [Fintype I] {d : ℕ}

def dir (i : Fin d) : Space d := EuclideanSpace.single i 1

variable (S : System F (Fin d) I) (N : ℕ)

def System.jac (x : Space d) : ℂ :=
  let P := symbolDeriv N S.P x
  P (dir S.k) * conj (P (dir S.l)) - P (dir S.l) * conj (P (dir S.k))

def System.locus : Set (Space d) := {x | evalRing N x S.P = 0 ∧ S.jac N x ≠ 0}

theorem continuous_symbolDeriv (p : Poly d) (v : Space d) :
    Continuous (fun x => symbolDeriv N p x v) := by
  simp_rw [symbolDeriv_apply]
  unfold Criterion.derivative
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul
    (Complex.continuous_conj.comp (continuous_const.mul (continuous_e _)))

theorem System.jac_cont : Continuous (S.jac N) := by
  have ha := continuous_symbolDeriv N S.P (dir S.k)
  have hb := continuous_symbolDeriv N S.P (dir S.l)
  exact (ha.mul (Complex.continuous_conj.comp hb)).sub (hb.mul (Complex.continuous_conj.comp ha))

variable {S N}

omit [Fintype I] in
theorem System.represents_a (S : System F (Fin d) I) :
    Represents (extendWeight ℂ S.a) (dir S.k) := by
  rw [System.a,extend_coordW]
  exact represents_coord _

omit [Fintype I] in
theorem System.represents_b (S : System F (Fin d) I) :
    Represents (extendWeight ℂ S.b) (dir S.l) := by
  rw [System.b,extend_coordW]
  exact represents_coord _

theorem System.jac_eq (hs : Reflected S) (hneg : ∀ i, ∃ j, S.v j = -S.v i)
    (N : ℕ) (x : Space d) :
    S.jac N x = factor N ^ 2 * evalRing N x (extendCoeffs ℂ (minor S.a S.b S.p S.q)) := by
  unfold System.jac
  dsimp only
  rw [← S.derivative_conj hs hneg, ← S.derivative_conj hs hneg, ← extend_minor,
    S.represents_a.euler_derivative, S.represents_b.euler_derivative,
    S.represents_b.euler_derivative, S.represents_a.euler_derivative,minor,map_sub,map_mul,map_mul]
  unfold System.P System.Q
  ring

theorem System.base_point (hs : Reflected S) (hneg : ∀ i, ∃ j, S.v j = -S.v i) (hN : 0 < N) :
    (0 : Space d) ∈ S.locus N := by
  constructor
  · rw [evalRing_zero,System.P,aug_extend,System.p,poly_aug,map_zero]
  · rw [System.jac_eq hs hneg,evalRing_zero,aug_extend]
    apply mul_ne_zero (pow_ne_zero _ (factor_ne_zero hN))
    exact (map_ne_zero_iff _ (algebraMap F ℂ).injective).mpr
      (S.gen.transverse_minor S.σ S.plus S.kl)

theorem System.locus_surjective (hs : Reflected S) (hneg : ∀ i, ∃ j, S.v j = -S.v i)
    {x : Space d} (hx : x ∈ S.locus N) (z : ℂ) :
    ∃ v, Criterion.derivative N S.P x v = z ∧ Criterion.derivative N S.Q x v = conj z := by
  obtain ⟨v,hv⟩ := surjectivity_of_minor (P := symbolDeriv N S.P x) (dir S.k) (dir S.l) hx.2 z
  exact ⟨v,(symbolDeriv_apply N S.P x v).symm.trans hv,by
    rw [← symbolDeriv_apply,S.derivative_conj hs hneg,hv]⟩

theorem System.determinant (hs : Reflected S) (hneg : ∀ i, ∃ j, S.v j = -S.v i)
    (N : ℕ) (x : Space d) (f : Poly d) :
    let a := dir S.k
    let b := dir S.l
    let P := symbolDeriv N S.P x
    let F' := symbolDeriv N f x
    (P a * conj (P b) - P b * conj (P a)) * F' S.W +
    (P b * conj (P S.W) - P S.W * conj (P b)) * F' a +
    (P S.W * conj (P a) - P a * conj (P S.W)) * F' b =
      factor N ^ 3 * evalRing N x (S.deriv ℂ f) := by
  dsimp only
  simp only [← S.derivative_conj hs hneg N x]
  simp only [S.represents_a.euler_derivative,
    S.represents_b.euler_derivative, (S.represents_w hs).euler_derivative]
  unfold System.deriv System.P System.Q
  rw [tangent_apply]
  simp only [minor,map_add,map_mul,map_sub]
  ring

theorem System.locus_stable (hs : Reflected S) (hneg : ∀ i, ∃ j, S.v j = -S.v i)
    (hN : 0 < N) (f : Poly d) (hf : ∀ x ∈ S.locus N, evalRing N x f = 0) :
    ∀ x ∈ S.locus N, evalRing N x (S.deriv ℂ f) = 0 := by
  intro x hx
  have hev : ∀ᶠ y in 𝓝 x, evalRing N y S.P = evalRing N x S.P → evalRing N y f = 0 := by
    filter_upwards [(S.jac_cont N).continuousAt.eventually_ne hx.2] with y hy he
    exact hf y ⟨he.trans hx.1,hy⟩
  have h := tangent_determinant_zero (evalRing_deriv N S.P x) (evalRing_deriv N f x).hasFDerivAt
    hev (dir S.k) (dir S.l) S.W hx.2
  have he := (S.determinant hs hneg N x f).symm.trans h
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (factor_ne_zero hN))

theorem System.locus_flat (hs : Reflected S) (hneg : ∀ i, ∃ j, S.v j = -S.v i)
    (hN : 0 < N) (f : Poly d) (hf : ∀ x ∈ S.locus N, evalRing N x f = 0) :
    f ∈ (S.deriv ℂ).flat aug := by
  refine Differential.mem_of_stable _ _ (P := fun g => ∀ x ∈ S.locus N, evalRing N x g = 0)
    (System.locus_stable hs hneg hN) (fun g hg => ?_) hf
  rw [← evalRing_zero N]
  exact hg 0 (System.base_point hs hneg hN)

theorem System.locus_joint (hs : Reflected S) (hneg : ∀ i, ∃ j, S.v j = -S.v i)
    (hN : 0 < N) (T : Finset (Poly d))
    (h : ∀ f ∈ T, ∃ x ∈ S.locus N, Criterion.eval N f x ≠ 0) :
    ∃ x ∈ S.locus N, ∀ f ∈ T, Criterion.eval N f x ≠ 0 := by
  let test := fun x : S.locus N => evalRing N x.val
  have hp : ∀ x, test x S.P = 0 := fun x => x.property.1
  have hq : ∀ x, test x S.Q = 0 := fun x => by
    unfold test
    rw [S.eval_conj hs hneg,x.property.1,map_zero]
  have hv : ∀ f, (∀ x, test x f = 0) → f ∈ (S.deriv ℂ).flat aug :=
    fun f hf => System.locus_flat hs hneg hN f (fun x hx => hf ⟨x,hx⟩)
  have hn : ∀ f ∈ T, ∃ x, test x f ≠ 0 := by
    intro f hf
    obtain ⟨x,hx,hfx⟩ := h f hf
    exact ⟨⟨x,hx⟩,hfx⟩
  obtain ⟨x,hx⟩ := S.simultaneous test hp hq hv T id hn
  exact ⟨x,x.property,hx⟩

end RieszBases.Relations
