module

public import RieszBases.Sufficiency.Criterion.Sampling

@[expose] public section

/-!
# The kernel of restriction to the patch

The two translated polynomial generators identify the kernel over a
fibre with two copies of the smaller set. This gives the starting rank
and independence of the exterior columns.
-/
open Set MeasureTheory Module AddMonoidAlgebra
open scoped ComplexConjugate Pointwise

noncomputable section
namespace RieszBases.Criterion

open Relations

variable {d N : ℕ} {P A Z : Set (Space d)}

def sites (D : Set (Index d)) : Submodule ℂ (Poly d) where
  carrier := {f | Supported D f}
  zero_mem' := by intro i hi; simp at hi
  add_mem' := fun hx hy => Supported.add hx hy
  smul_mem' := by
    intro a f hf i hi
    rw [coeff_smul] at hi
    exact hf _ (Finsupp.support_smul hi)

def atom (m : Index d) : Poly d := single m 1

theorem atom_mem {D : Set (Index d)} {m : Index d} (hm : m ∈ D) :
    atom m ∈ sites D := by
  intro i hi
  simp [atom] at hi
  exact hi ▸ hm


theorem atom_independent : LinearIndependent ℂ (atom (d := d)) :=
  LinearIndependent.of_comp (coeffLinearEquiv ℂ).toLinearMap
    (Finsupp.linearIndependent_single_one ℂ (Index d))

theorem sum_atom (f : Poly d) :
    ∑ m ∈ f.coeff.support, f.coeff m • atom m = f := by
  calc
    _ = ∑ m ∈ f.coeff.support, single m (f.coeff m) :=
      Finset.sum_congr rfl fun m _ => by simp [atom,smul_single]
    _ = _ := sum_coeff_single f

theorem sites_eq_span (D : Set (Index d)) :
    sites D = Submodule.span ℂ (atom '' D) := by
  refine le_antisymm (fun f hf => ?_) (Submodule.span_le.mpr ?_)
  · rw [← sum_atom f]
    exact Submodule.sum_mem _ (fun m hm => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_image_of_mem _ (hf m hm))))
  · rintro _ ⟨m,hm,rfl⟩
    exact atom_mem hm

theorem sites_finite {D : Set (Index d)} (h : D.Finite) :
    FiniteDimensional ℂ (sites D) := by
  rw [sites_eq_span]
  exact FiniteDimensional.span_of_finite _ (h.image _)

theorem sites_rank {D : Set (Index d)} (h : D.Finite) :
    finrank ℂ (sites D) = D.ncard := by
  let := h.fintype
  rw [sites_eq_span,Set.image_eq_range,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (atom_independent.comp _ Subtype.val_injective)

namespace Patch

variable (H : Patch N P A Z) (y : Space d)

def restrictEval := H.evaluate.domRestrict (sites (fibre N P y))

theorem range_restrictEval :
    LinearMap.range (H.restrictEval y) = Steps.initial H y := by
  rw [restrictEval,LinearMap.range_domRestrict,sites_eq_span,Submodule.map_span,
    Set.image_image]
  simp only [atom,evaluate_mono,Steps.initial]

theorem supported_mul {f : Poly d}
    (hs : ∀ m ∈ f.coeff.support, ∀ a ∈ A, a + scaled N m ∈ P)
    {g : Poly d} (hg : Supported (fibre N A y) g) :
    Supported (fibre N P y) (f*g) := by
  have hf : Supported (f.coeff.support : Set (Index d)) f := fun _ h => h
  apply (hf.mul hg).mono
  rintro _ ⟨m,hm,n,hn,rfl⟩
  change y + scaled N (m+n) ∈ P
  rw [scaled_add,add_comm (scaled N m),← add_assoc]
  exact hs m hm _ hn

theorem supported_pair {f g : Poly d} (hf : Supported (fibre N A y) f)
    (hg : Supported (fibre N A y) g) :
    Supported (fibre N P y) (H.p * f + H.q * g) :=
  (supported_mul y H.supportP hf).add (supported_mul y H.supportQ hg)

theorem evaluate_pair (f g : Poly d) : H.evaluate (H.p * f + H.q * g) = 0 := by
  funext x
  change evalHom N x.val _ = 0
  rw [map_add,map_mul,map_mul,evalHom_apply,evalHom_apply,evalHom_apply,evalHom_apply,
    (H.zero x x.property).1,(H.zero x x.property).2,zero_mul,zero_mul,add_zero]

def kernelMap :
    (sites (fibre N A y) × sites (fibre N A y)) →ₗ[ℂ] LinearMap.ker (H.restrictEval y) where
  toFun p := ⟨⟨H.p * p.1.val + H.q * p.2.val, H.supported_pair y p.1.property p.2.property⟩,
    H.evaluate_pair _ _⟩
  map_add' := by
    intro x z
    apply Subtype.ext
    apply Subtype.ext
    change H.p * (x.1.val + z.1.val) + H.q * (x.2.val + z.2.val) = _
    simp [mul_add]; abel
  map_smul' := by
    intro c x
    apply Subtype.ext
    apply Subtype.ext
    simp [smul_add]

theorem kernelMap_bijective (hz : P ⊆ Z) : Function.Bijective (H.kernelMap y) := by
  have hh (f : LinearMap.ker (H.restrictEval y)) :
      ∃! UV : Poly d × Poly d, Supported (fibre N A y) UV.1 ∧ Supported (fibre N A y) UV.2 ∧
        f.val.val = H.p * UV.1 + H.q * UV.2 := by
    refine H.kernel y f.val.val (Supported.mono f.val.property (fun _ hm => hz hm)) ?_
    intro x hx
    have h : H.evaluate f.val.val = 0 := f.property
    rw [← H.evaluate_apply f.val.val ⟨x,hx⟩,h]
    rfl
  constructor
  · intro p q he
    have e : (p.1.val,p.2.val) = (q.1.val,q.2.val) :=
      (hh (H.kernelMap y p)).unique ⟨p.1.property,p.2.property,rfl⟩
        ⟨q.1.property,q.2.property,by rw [he]; rfl⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  · intro f
    obtain ⟨⟨u,v⟩,⟨hu,hv,he⟩,_⟩ := hh f
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩),Subtype.ext (Subtype.ext he.symm)⟩

theorem initial_rank (hz : P ⊆ Z)
    (hp : (fibre N P y).Finite) (ha : (fibre N A y).Finite) :
    finrank ℂ (Steps.initial H y) + 2 * (fibre N A y).ncard = (fibre N P y).ncard := by
  have := sites_finite hp
  have := sites_finite ha
  have he := (LinearEquiv.ofBijective (H.kernelMap y) (H.kernelMap_bijective y hz)).finrank_eq
  have hr := LinearMap.finrank_range_add_finrank_ker (H.restrictEval y)
  rw [H.range_restrictEval,← he,Module.finrank_prod,sites_rank hp,sites_rank ha,← two_mul] at hr
  exact hr


theorem supported_of_initial {f : Poly d} (hz : P ⊆ Z)
    (hf : Supported (fibre N Z y) f)
    (he : H.evaluate f ∈ Steps.initial H y) :
    Supported (fibre N P y) f := by
  rw [← range_restrictEval] at he
  obtain ⟨g,hg⟩ := he
  have hg' : H.evaluate g.val = H.evaluate f := hg
  have hgz : g.val ∈ sites (fibre N Z y) :=
    Supported.mono g.property (fun _ hm => hz hm)
  have he' : H.evaluate (f - g.val) = 0 := by rw [map_sub,hg',sub_self]
  obtain ⟨⟨u,v⟩,⟨hu,hv,heq⟩,_⟩ := H.kernel y (f - g.val)
    ((sites (fibre N Z y)).sub_mem hf hgz) (by
      intro x hx
      exact (H.evaluate_apply _ ⟨x,hx⟩).symm.trans (congrFun he' _))
  rw [sub_eq_iff_eq_add.mp heq]
  exact (H.supported_pair y hu hv).add g.property

/-- Independence modulo the initial span, including all the columns
with exponent in the exterior set at once. -/
theorem exterior_independent (hz : P ⊆ Z) :
    LinearIndependent ℂ (fun m : fibre N (Z \ P) y =>
      (Steps.initial H y).mkQ (Steps.mono H m)) := by
  rw [linearIndependent_iff']
  intro s a he
  let f := ∑ m ∈ s, a m • atom m.val
  have hf : Supported (fibre N (Z \ P) y) f :=
    (sites _).sum_mem fun m _ => (sites _).smul_mem _ (atom_mem m.property)
  have he' : H.evaluate f ∈ Steps.initial H y := by
    rw [← Submodule.ker_mkQ (Steps.initial H y), LinearMap.mem_ker]
    simpa only [f,atom,map_sum,map_smul,evaluate_mono] using he
  have hp := H.supported_of_initial y hz (hf.mono (fun _ hm => hm.1)) he'
  have h0 : f = 0 := by
    apply AddMonoidAlgebra.ext
    ext m
    by_cases h : m ∈ f.coeff.support
    · exact ((hf _ h).2 (hp _ h)).elim
    · exact Finsupp.notMem_support_iff.mp h
  exact linearIndependent_iff'.mp (atom_independent.comp _ Subtype.val_injective) s a h0

end Patch
end RieszBases.Criterion
