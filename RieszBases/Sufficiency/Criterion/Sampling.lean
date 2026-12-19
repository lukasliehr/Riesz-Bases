module

public import RieszBases.Sufficiency.Evaluation
public import RieszBases.Sufficiency.Criterion.Steps

@[expose] public section

/-!
# Simultaneous sampling using finite joint nonvanishing

A variant of `Evaluation.exists_samples` with algebraic separation in
place of a Baire category argument.
-/
open Set Module

noncomputable section
namespace RieszBases.Criterion

open Evaluation

section General

variable {X ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
  (ev : ∀ i, X → V i →ₗ[ℂ] ℂ)

theorem exists_samples_joint (hsep : ∀ z : ∀ i, V i,
    ∃ p, ∀ i, z i ≠ 0 → ev i p (z i) ≠ 0)
    (N : ℕ) (hN : ∀ i, finrank ℂ (V i) ≤ N) :
    ∃ s : ℕ → X, ∀ i, Function.Bijective (sample ev s (finrank ℂ (V i)) i) := by
  classical
  have aux (m : ℕ) : ∃ s : ℕ → X, ∀ n ≤ m, ∀ i,
      finrank ℂ (LinearMap.ker (sample ev s n i)) ≤ finrank ℂ (V i) - n := by
    induction m with
    | zero =>
      obtain ⟨p,_⟩ := hsep 0
      refine ⟨fun _ => p, fun n hn i => ?_⟩
      rw [Nat.eq_zero_of_le_zero hn, Nat.sub_zero]
      exact Submodule.finrank_le _
    | succ m ih =>
      obtain ⟨s, hs⟩ := ih
      let K := fun i => LinearMap.ker (sample ev s m i)
      have good (i : ι) : ∃ z ∈ K i, K i ≠ ⊥ → z ≠ 0 := by
        by_cases h : K i = ⊥
        · exact ⟨0, Submodule.zero_mem _,fun h' => (h' h).elim⟩
        obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
        exact ⟨x,hx,fun _ => hx'⟩
      choose z hz hnz using good
      obtain ⟨p,hp⟩ := hsep z
      let t := Function.update s m p
      have ht (k : ℕ) (hk : k < m) : t k = s k := Function.update_of_ne hk.ne _ _
      refine ⟨t, fun n hn i => ?_⟩
      rcases lt_or_eq_of_le hn with h | rfl
      · have he : sample ev t n i = sample ev s n i := by
          ext x j
          change ev i (t j) x = ev i (s j) x
          rw [ht j (by omega)]
        rw [he]
        exact hs n (by omega) i
      · let L := LinearMap.ker (sample ev t (m+1) i)
        have hle : L ≤ K i := by
          intro x hx
          apply (mem_ker ev s m i x).mpr
          intro k hk
          rw [← ht k hk]
          exact (mem_ker ev t (m+1) i x).mp hx k (by omega)
        by_cases h0 : K i = ⊥
        · have hl : L = ⊥ := le_bot_iff.mp (hle.trans_eq h0)
          rw [Submodule.finrank_eq_zero.mpr hl]
          exact Nat.zero_le _
        let x := z i
        have hx := hz i
        have hxp := hp i (hnz i h0)
        have hlt : L < K i := lt_of_le_not_ge hle fun hge => by
          have h := (mem_ker ev t (m+1) i x).mp (hge hx) m (Nat.lt_succ_self _)
          exact hxp (by simpa [t] using h)
        have hdrop := Submodule.finrank_lt_finrank_of_lt hlt
        have hbound : finrank ℂ (K i) ≤ finrank ℂ (V i) - m := hs m le_rfl i
        change finrank ℂ L ≤ _
        omega
  obtain ⟨s, hs⟩ := aux N
  refine ⟨s, fun i => ?_⟩
  have h := hs _ (hN i) i
  rw [Nat.sub_self] at h
  have hinj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_pi, Fintype.card_fin])).mp hinj⟩

end General

variable {d N J : ℕ} {P A Z : Set (Space d)}

open AddMonoidAlgebra
open scoped ComplexConjugate

theorem scaled_add (N : ℕ) (m n : Index d) :
    scaled N (m+n) = scaled N m + scaled N n := by
  ext i
  simp [scaled,intVec,mul_add]

@[simp] theorem scaled_zero (N : ℕ) : scaled (d := d) N 0 = 0 := by
  ext i; simp [scaled,intVec]

@[simp] theorem scaled_neg (N : ℕ) (m : Index d) : scaled N (-m) = -scaled N m := by
  ext i; simp [scaled,intVec]

def evalHom (N : ℕ) (x : Space d) : Poly d →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ _ {
    toFun := fun a => conj (e (scaled N a.toAdd) x)
    map_one' := by simp [e]
    map_mul' := fun a b => by
      simp only [toAdd_mul,scaled_add,e_add_left,map_mul] }

theorem evalHom_apply (N : ℕ) (x : Space d) (f : Poly d) :
    evalHom N x f = eval N f x := by
  simp [evalHom,AddMonoidAlgebra.lift_apply,eval,Finsupp.sum]

namespace Patch
variable (H : Patch N P A Z)

def evaluate : Poly d →ₗ[ℂ] (H.locus → ℂ) :=
  LinearMap.pi fun x => (evalHom N x.val).toLinearMap

theorem evaluate_apply (f : Poly d) (x : H.locus) :
    H.evaluate f x = eval N f x := evalHom_apply _ _ _

theorem evaluate_mono (m : Index d) :
    H.evaluate (single m 1) = Steps.mono H m := by
  funext x
  simp [evaluate_apply,eval,Steps.mono]

theorem samples {ι : Type} [Finite ι] (V : ι → Submodule ℂ (H.locus → ℂ))
    [∀ i, FiniteDimensional ℂ (V i)] (hV : ∀ i, V i ≤ LinearMap.range H.evaluate)
    (n : ℕ) (hn : ∀ i, finrank ℂ (V i) ≤ n) :
    ∃ s : ℕ → H.locus, ∀ i, Function.Bijective
      (fun z : V i => fun k : Fin (finrank ℂ (V i)) => z.val (s k)) := by
  classical
  let ev := fun i x => (LinearMap.proj x).comp (V i).subtype
  suffices hh : ∀ z : ∀ i, V i, ∃ p, ∀ i, z i ≠ 0 → ev i p (z i) ≠ 0 by
    obtain ⟨s,hs⟩ := exists_samples_joint ev hh n hn
    exact ⟨s,fun i => hs i⟩
  intro z
  let := Fintype.ofFinite ι
  have ht (i : ι) := hV i (z i).property
  choose f hf using fun i => (LinearMap.mem_range.mp (ht i))
  let t := (Finset.univ.filter fun i => z i ≠ 0).image f
  have hs : ∀ g ∈ t, ∃ x ∈ H.locus, eval N g x ≠ 0 := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    by_contra! h
    apply (Finset.mem_filter.mp hi).2
    exact Subtype.ext (by
      rw [← hf i]
      funext x; exact (H.evaluate_apply _ _).trans (h x x.property))
  obtain ⟨x,hx,h⟩ := H.joint t hs
  refine ⟨⟨x,hx⟩,fun i hi => ?_⟩
  change (z i).val ⟨x,hx⟩ ≠ 0
  rw [← hf i,evaluate_apply]
  exact h _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)

end Patch
end RieszBases.Criterion
