module

public import RieszBases.Sufficiency.Geometry.RunPlan
public import RieszBases.Sufficiency.Geometry.Brick

@[expose] public section

/-!
# Resetting the remainder to a smaller centered box

A reset never tests the polytope. Its window is the translated current
remainder, so any prescribed translation can be used. The cost is bounded
by 2d times the (d-1)-st power of the radius of the previous remainder.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace RieszBases.Construction

open Criterion Cuts

variable {d n N K : ℕ} {a b c δ ε η r : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S T D : Set (Space d)}

theorem Run.weaken {k K' : ℕ} {δ' : ℝ} {z : Counts N d}
    (h : Run C a δ ε K N S T D k c z) (hδ : δ' ≤ δ) (hk : K ≤ K') :
    Run C a δ' ε K' N S T D k c z := by
  obtain ⟨n,f,hn,hs,hl,hf,hsep,ht,hu,hz⟩ := h
  refine ⟨n,f,hn,hs,fun i => ?_,hf,hsep,ht,hu,hz⟩
  have H := hl i
  exact ⟨H.meas,H.window,H.update,H.away,fun hh => hδ.trans (H.radius hh),
    H.near,H.feasible,H.width,fun q hq => (H.quadrants q hq).trans hk⟩

theorem separated_empty_left (D : Set (Space d)) : Separated ∅ D :=
  ae_of_all _ fun _ _ _ h => h.elim

theorem separated_empty_right (D : Set (Space d)) : Separated D ∅ :=
  ae_of_all _ fun _ _ _ _ h => h.elim

namespace Brick

variable (R : Brick d) (t : Space d)

def resetCut (j : Bool × Fin d) : Cut d where
  axis := j.2
  orient _ := j.1
  β := if j.1 then R.hi j.2 + t j.2 else -R.lo j.2 - t j.2
  ω := 0
  apices := ∅

open scoped Classical in
def resetTests : Finset (Cut d) := Finset.univ.image (R.resetCut t)

theorem reset_card : (R.resetTests t).card ≤ 2*d := by
  classical
  exact (Finset.card_image_le).trans (by simp)

theorem reset_iff (x : Space d) :
    (∀ q ∈ R.resetTests t, q.accepts (x+t)) ↔ x ∈ R.carrier := by
  classical
  have hq (j : Bool × Fin d) :
      (R.resetCut t j).accepts (x+t) ↔
        if j.1 then x j.2 ≤ R.hi j.2 else R.lo j.2 ≤ x j.2 := by
    obtain ⟨s,i⟩ := j
    cases s <;> simp [Cut.accepts,resetCut,signed]
    constructor <;> (intro h; linarith)
  constructor
  · intro h i
    exact ⟨(hq (false,i)).mp (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
      (hq (true,i)).mp (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  · intro h q hmem
    obtain ⟨⟨s,i⟩,_,rfl⟩ := Finset.mem_image.mp hmem
    rw [hq]
    cases s
    · exact (h i).1
    · exact (h i).2

def reset (S : Set (Space d)) (r : ℝ) : Op d :=
  ⟨S,R.carrier,t,move t S,R.resetTests t,False,r⟩

theorem reset_legal (hS : S ⊆ cube0 d r) (hR : R.carrier ⊆ S)
    (hδ : δ ≤ r) (hε : 0 ≤ ε) : (R.reset t S r).Legal C a δ ε K := by
  classical
  have hw (x : Space d) (hx : x ∈ S) : x + t ∈ move t S := ⟨x,hx,add_comm _ _⟩
  refine ⟨R.closed.measurableSet,hw,?_,fun h => h.elim,fun _ => hδ,?_,?_,?_,?_⟩
  · intro x
    refine ⟨fun hx => ⟨hR hx,⟨hw _ (hR hx),(R.reset_iff t x).mpr hx⟩,fun h => h.elim⟩,
      fun h => (R.reset_iff t x).mp h.2.1.2⟩
  · intro _
    refine ⟨t,?_⟩
    rintro _ ⟨x,hx,rfl⟩ i
    rw [PiLp.add_apply,add_sub_cancel_left]
    exact hS hx i
  · intro _
    have hc := R.sub R.center_mem
    exact ⟨R.center+t,hw _ (hR hc),(R.reset_iff t _).mpr hc⟩
  · intro q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show q ∈ R.resetTests t from hq)
    exact ⟨le_rfl,hε⟩
  · intro q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show q ∈ R.resetTests t from hq)
    exact Nat.zero_le _

theorem reset_run (hN : 0 < N) (hS : S ⊆ cube0 d r) (hR : R.carrier ⊆ S)
    (hr : 0 ≤ r) (hδ : δ ≤ r) (hε : 0 ≤ ε) :
    Run C a δ ε K N S R.carrier ∅ (2*d) ((2*d : ℕ) * r^(d-1)) (tcharge N t S) := by
  have h := R.reset_legal (C := C) (a := a) (K := K) t hS hR hδ hε
  have h₀ : ∀ᵐ x ∂volume, ∀ s, x ∈ (R.reset t S r).out P s → signed s x ∈ (∅ : Set (Space d)) :=
    ae_of_all _ fun _ _ h => False.elim h.1
  have hh := Run.single _ h h₀ (ae_of_all _ fun _ _ _ h => False.elim h.1) N
  have hco : (R.reset t S r).cost ≤ (2*d : ℕ) * r^(d-1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast R.reset_card t) (pow_nonneg hr _)
  have he : (R.reset t S r).amount N = tcharge N t S := by
    rw [Op.amount_eq _ hN ((cube0_bounded d r).subset hS) h]
    change tcharge N t S - tcharge N t R.carrier = _
    rw [tcharge_boxStep hN _ R.step,sub_zero]
  rw [he] at hh
  exact hh.enlarge (Set.Subset.refl _) (R.reset_card t) hco

end Brick
end RieszBases.Construction
