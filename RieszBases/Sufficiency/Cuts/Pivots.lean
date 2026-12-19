module

public import RieszBases.Sufficiency.Cuts.Trace
public import RieszBases.Sufficiency.Criterion.Kernel

@[expose] public section

/-!
# Detecting columns by private exterior exponents
-/
open Set MeasureTheory Filter Module

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d J : ℕ} {P A Z O : Set (Space d)}

def occupiedSpan (H : Patch N P A Z) (O : Set (Space d)) (y : Space d) :=
  Submodule.span ℂ (Steps.mono H '' fibre N O y)

theorem mono_mem (H : Patch N P A Z) {y : Space d} {m : Index d}
    (h : y + scaled N m ∈ O) : Steps.mono H m ∈ occupiedSpan H O y :=
  Submodule.subset_span (Set.mem_image_of_mem _ h)

theorem private_exponent (H : Patch N P A Z) (hP : P ⊆ O) (hZ : O ⊆ Z)
    (y : Space d) (m : Index d) (hm : y + scaled N m ∈ Z \ O) :
    ∃ ℓ : (H.locus → ℂ) →ₗ[ℂ] ℂ, occupiedSpan H O y ≤ LinearMap.ker ℓ ∧
      ∀ n, y + scaled N n ∈ Z → ℓ (Steps.mono H n) = if m = n then 1 else 0 := by
  let e : fibre N (Z \ P) y := ⟨m,hm.1,fun h => hm.2 (hP h)⟩
  let q := (Steps.initial H y).mkQ
  let v := fun n : fibre N (Z \ P) y => q (Steps.mono H n)
  have hi : LinearIndependent ℂ v := H.exterior_independent y (hP.trans hZ)
  obtain ⟨f,hf⟩ := LinearMap.exists_extend hi.repr
  let ℓ := (Finsupp.lapply e).comp (f.comp q)
  have he (n : Index d) (hn : y + scaled N n ∈ Z) :
      ℓ (Steps.mono H n) = if m = n then 1 else 0 := by
    by_cases h : y + scaled N n ∈ P
    · have hq : q (Steps.mono H n) = 0 := by
        rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
        exact mono_mem H h
      have hmn : m ≠ n := by rintro rfl; exact hm.2 (hP h)
      simp [ℓ,hq,hmn]
    · let i : fibre N (Z \ P) y := ⟨n,hn,h⟩
      let x : Submodule.span ℂ (Set.range v) :=
        ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
      have hh : f (v i) = Finsupp.single i 1 :=
        (LinearMap.congr_fun hf x).trans (hi.repr_eq_single i x rfl)
      change f (v i) e = _
      rw [hh,Finsupp.single_apply]
      have he : i = e ↔ m = n := by
        rw [Subtype.ext_iff]; exact eq_comm
      simp only [he]
  refine ⟨ℓ,Submodule.span_le.mpr ?_,he⟩
  rintro _ ⟨n,hn,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,he _ (hZ hn)]
  exact ite_eq_right (show m ≠ n from fun h => hm.2 (by rw [h]; exact hn))

section Abstract

variable {I V : Type*} [AddCommGroup V] [Module ℂ V]

theorem quotient_independent (W : Submodule ℂ V) (v : I → V) (first : I → Prop)
    (h : ∀ i, ∃ ℓ : V →ₗ[ℂ] ℂ, W ≤ LinearMap.ker ℓ ∧ ℓ (v i) ≠ 0 ∧
      ∀ j, i ≠ j → (first i ∨ ¬first j) → ℓ (v j) = 0) :
    LinearIndependent ℂ (fun i => W.mkQ (v i)) := by
  classical
  rw [linearIndependent_iff']
  intro s a he
  have hw : ∑ i ∈ s, a i • v i ∈ W := by
    rw [← Submodule.ker_mkQ W,LinearMap.mem_ker,map_sum]
    simpa only [map_smul] using he
  have aux (i : I) (hi : i ∈ s) (h' : first i ∨ ∀ j ∈ s, first j → a j = 0) :
      a i = 0 := by
    obtain ⟨ℓ,hℓ,hne,hzero⟩ := h i
    have hz := LinearMap.mem_ker.mp (hℓ hw)
    rw [map_sum,Finset.sum_eq_single_of_mem i hi,map_smul,smul_eq_mul] at hz
    · exact (mul_eq_zero.mp hz).resolve_right hne
    · intro j hj hji
      rw [map_smul]
      by_cases hp : first i ∨ ¬first j
      · rw [hzero _ (Ne.symm hji) hp,smul_zero]
      have h₁ := h'.resolve_left (fun h => hp (.inl h))
      rw [h₁ j hj (by tauto),zero_smul]
  exact fun i hi => aux i hi (.inr fun j hj h => aux j hj (.inl h))

end Abstract


section Abstract
variable {I K V : Type*} [AddCommGroup V] [Module ℂ V]

theorem quotient_sublist {W U : Submodule ℂ V} (v : I → V)
    (hi : LinearIndependent ℂ (fun i => W.mkQ (v i))) (g : K → I) (hg : Function.Injective g)
    (hu : U ≤ W ⊔ Submodule.span ℂ (v '' (Set.range g)ᶜ)) :
    LinearIndependent ℂ (fun k => U.mkQ (v (g k))) := by
  classical
  obtain ⟨f,hf⟩ := LinearMap.exists_extend hi.repr
  apply quotient_independent _ (v ∘ g) (fun _ => True)
  intro k
  let ℓ := (Finsupp.lapply (g k)).comp (f.comp W.mkQ)
  have he (i : I) : ℓ (v i) = if i = g k then 1 else 0 := by
    let x := fun i => W.mkQ (v i)
    let w : Submodule.span ℂ (Set.range x) :=
      ⟨x i,Submodule.subset_span (Set.mem_range_self i)⟩
    have hh : f (x i) = Finsupp.single i 1 :=
      (LinearMap.congr_fun hf w).trans (hi.repr_eq_single i w rfl)
    change f (x i) (g k) = _
    rw [hh,Finsupp.single_apply]
  refine ⟨ℓ,hu.trans (sup_le ?_ (Submodule.span_le.mpr ?_)),by simp [he],?_⟩
  · intro z hz
    have hq : W.mkQ z = 0 := by rw [← LinearMap.mem_ker,Submodule.ker_mkQ]; exact hz
    simp [ℓ,hq]
  · rintro _ ⟨i,h,rfl⟩
    exact LinearMap.mem_ker.mpr ((he i).trans (ite_eq_right fun e => h ⟨k,e.symm⟩))
  · intro l hkl _
    exact (he _).trans (ite_eq_right fun e => hkl (hg e.symm))
end Abstract

end RieszBases.Cuts
