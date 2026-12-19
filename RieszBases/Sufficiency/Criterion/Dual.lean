module

public import RieszBases.Sufficiency.Criterion.Resolver

@[expose] public section

/-!
# Dual coordinate equations for the physical synthesis map
-/

open Set Module AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section
namespace RieszBases.Criterion

open Relations

variable {d N : ℕ} {P A Z : Set (Space d)}

def readPoly (x : Index d → ℂ) : Poly d →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun m => conj (x m))).comp (coeffLinearEquiv ℂ).toLinearMap

def probe (x : Index d → ℂ) (f : Poly d) := conj (readPoly x f)

theorem read_atom (x : Index d → ℂ) (m : Index d) : readPoly x (atom m) = conj (x m) := by
  change Finsupp.linearCombination ℂ _ (Finsupp.single m 1) = _
  simp

theorem probe_atom (x : Index d → ℂ) (m : Index d) : probe x (atom m) = x m := by
  rw [probe,read_atom,Complex.conj_conj]

theorem probe_eq (x : Index d → ℂ) (f : Poly d) :
    probe x f = ∑ m ∈ f.coeff.support, conj (f.coeff m) * x m := by
  unfold probe
  conv_lhs => rw [← sum_atom f]
  simp [map_sum,read_atom]

theorem probe_mul (x : Index d → ℂ) (f : Poly d) (n : Index d) :
    probe x (f * atom n) = ∑ m ∈ f.coeff.support, conj (f.coeff m) * x (n + m) := by
  unfold probe
  have he (m : Index d) : atom m * atom n = atom (n + m) := by
    rw [atom,atom,single_mul_single,mul_one,add_comm]
    rfl
  conv_lhs => rw [← sum_atom f]
  simp only [Finset.sum_mul,smul_mul_assoc,he,map_sum,map_smul,read_atom,
    smul_eq_mul,map_mul,Complex.conj_conj]

theorem probe_add (x : Index d → ℂ) (f g : Poly d) :
    probe x (f + g) = probe x f + probe x g := by simp [probe]

theorem probe_smul (x : Index d → ℂ) (f : Poly d) (c : ℂ) :
    probe x (c • f) = conj c * probe x f := by simp [probe]

@[simp] theorem probe_zero (x : Index d → ℂ) : probe x 0 = 0 := by simp [probe]

namespace Patch

variable (H : Patch N P A Z)

def generator (s : Bool) := if s then H.p else H.q

def Matches (D B : Set (Index d)) (x a : Index d → ℂ) (b : Bool → Index d → ℂ) :=
  (∀ n ∈ H.select D, x n = a n) ∧
  ∀ s n, n ∈ B → probe x (H.generator s * atom n) = b s n

def solveAt (R : Poly d →ₗ[ℂ] Triple d) (a : Index d → ℂ)
    (b : Bool → Index d → ℂ) (n : Index d) :=
  let u := R (atom n)
  probe a u.1 + (probe (b true) u.2.1 + probe (b false) u.2.2)

private theorem solveAt_probe (R : Poly d →ₗ[ℂ] Triple d) (a : Index d → ℂ)
    (b : Bool → Index d → ℂ) (f : Poly d) :
    probe (solveAt R a b) f =
      probe a (R f).1 + (probe (b true) (R f).2.1 + probe (b false) (R f).2.2) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [probe_add,hx,hy,map_add,Prod.fst_add,Prod.snd_add]
    ring
  | single m c =>
    have he : (single m c : Poly d) = c • atom m := by simp [atom,smul_single]
    rw [he,probe_smul,probe_atom,map_smul]
    simp only [Prod.smul_fst,Prod.smul_snd,probe_smul,solveAt]
    ring

variable {H} {D B : Set (Index d)} {R : Poly d →ₗ[ℂ] Triple d}

theorem Solves.matches (h : H.Solves D B R) (a : Index d → ℂ) (b : Bool → Index d → ℂ) :
    H.Matches D B (solveAt R a b) a b := by
  have h0 : Supported B (0 : Poly d) := (sites B).zero_mem
  have h0' : Supported (H.select D) (0 : Poly d) := (sites _).zero_mem
  constructor
  · intro n hn
    have e := h.2 _ _ _ (atom_mem hn) h0 h0
    simp only [mul_zero,add_zero] at e
    simp [solveAt,e,probe_atom]
  · intro s n hn
    rw [solveAt_probe]
    cases s
    · have e := h.2 _ _ _ h0' h0 (atom_mem hn)
      simp only [mul_zero,zero_add] at e
      simp [generator,e,probe_atom]
    · have e := h.2 _ _ _ h0' (atom_mem hn) h0
      simp only [mul_zero,zero_add,add_zero] at e
      simp [generator,e,probe_atom]

theorem probe_ext {x y : Index d → ℂ} (h : ∀ n ∈ D, x n = y n)
    {f : Poly d} (hf : Supported D f) : probe x f = probe y f := by
  rw [probe_eq,probe_eq]
  exact Finset.sum_congr rfl fun n hn => by rw [h n (hf _ hn)]

theorem probe_product {x y : Index d → ℂ} {g : Poly d}
    (h : ∀ n ∈ D, probe x (g * atom n) = y n)
    {f : Poly d} (hf : Supported D f) : probe x (g*f) = probe y f := by
  conv_lhs => rw [← sum_atom f]
  rw [probe_eq y]
  unfold probe
  rw [Finset.mul_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [mul_smul_comm,map_smul,smul_eq_mul,map_mul]
  exact congrArg _ (h n (hf _ hn))

theorem Solves.unique (h : H.Solves D B R) {x a : Index d → ℂ}
    {b : Bool → Index d → ℂ} (hm : H.Matches D B x a b) (n : Index d) (hn : n ∈ D) :
    x n = solveAt R a b n := by
  obtain ⟨h₁,h₂,h₃,e⟩ := h.1 _ (atom_mem hn)
  conv_lhs => rw [← probe_atom x n,e,probe_add,probe_add]
  rw [probe_ext hm.1 h₁]
  exact congrArg (probe a (R (atom n)).1 + ·) (congrArg₂ (· + ·)
    (probe_product (hm.2 true) h₂) (probe_product (hm.2 false) h₃))

end Patch
end RieszBases.Criterion
