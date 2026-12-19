module

public import RieszBases.Sufficiency.Cuts.Program

@[expose] public section

/-!
# Splitting the prescribed cuts into requests

Assign each nontrivial cut two requests. The first uses the finite
union of quadrants and the second is a flat upper cap.
-/
open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d K J : ℕ} {a η θ ε τ δ c : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S T : State d} {f : Frame d}

def Cut.frame (c : Cut d) : Frame d := (c.axis,c.orient)

namespace Plan
variable (L : Plan d J) (R : Fin J → ℝ)

abbrev Job := Σ i : Fin J, (L.tests i) × Bool

def relevant (p : L.Job) :=
  ¬∀ z ∈ L.W p.1, p.2.1.val.accepts z

abbrev Filtered (f : Frame d) := {p : L.Job // L.relevant p ∧ p.2.1.val.frame = f}

open scoped Classical in
instance filtered_fintype (f : Frame d) : Fintype (L.Filtered f) := Fintype.ofFinite _

def data (p : L.Job) : Request d where
  W := L.W p.1
  β := p.2.1.val.β + if p.2.2 then 0 else p.2.1.val.ω
  Y := if p.2.2 then p.2.1.val.apices else ∅
  R := R p.1

def requests (f : Frame d) (p : L.Filtered f) := L.data R p.val

theorem job_card : Fintype.card L.Job = 2 * ∑ i, (L.tests i).card := by
  classical
  simp [Job,Fintype.card_sigma,Fintype.card_prod,Finset.mul_sum,mul_comm]

theorem job_cost :
    ∑ p : L.Job, R p.1 ^ (d-1) = 2 * L.cost R := by
  classical
  rw [Fintype.sum_sigma,cost,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [Fintype.card_prod]; ring

variable {L R}

namespace Budget
variable (h : L.Budget R c δ ε K)

include h

theorem card (f : Frame d) : Fintype.card (L.Filtered f) ≤ 2*K := by
  refine (Fintype.card_le_of_injective (fun p : L.Filtered f => p.val)
    Subtype.val_injective).trans ?_
  rw [L.job_card]
  exact Nat.mul_le_mul_left _ h.size

theorem radius_pos (hδ : 0 < δ) (p : L.Job) : 0 < R p.1 :=
  hδ.trans_le (h.radius _ ⟨_,p.2.1.property⟩)

theorem subcost (hδ : 0 < δ) (f : Frame d) :
    ∑ p : L.Filtered f, (L.requests R f p).R ^ (d-1) ≤ 2*c := by
  classical
  let s := Finset.univ.image (fun i : L.Filtered f => i.val)
  have he : ∑ p ∈ s, R p.1 ^ (d-1) ≤ ∑ p : L.Job, R p.1 ^ (d-1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
      pow_nonneg (h.radius_pos hδ p).le _
  unfold s at he
  rw [Finset.sum_image Subtype.val_injective.injOn,L.job_cost] at he
  exact he.trans (by linarith [h.total])


theorem small (f : Frame d) (p : L.Filtered f) : (L.requests R f p).Small f ε δ K := by
  classical
  rcases p with ⟨⟨j,t,s⟩,hp,hf⟩
  change t.val.frame = f at hf
  subst f
  let c := t.val
  have hc : c ∈ L.tests j := t.property
  have hne : (L.tests j).Nonempty := ⟨_,hc⟩
  obtain ⟨x,hx⟩ := h.near j hne
  refine ⟨h.radius _ hne,⟨x,hx⟩,?_,?_⟩
  · intro z hz
    obtain ⟨v,hv⟩ := h.feasible j hne
    have hv' := hv.2 c hc
    change ¬∀ z ∈ L.W j, c.accepts z at hp
    push Not at hp
    obtain ⟨w,hw,hw'⟩ := hp
    have hbound (u) (hu : u ∈ L.W j) :
        |c.frame.proj z c.axis - c.frame.proj u c.axis| ≤ R j + R j := by
      rw [← Frame.tang,Frame.abs_tang]
      exact ((hx z hz).trans (hx u hu).symm) _
    have h₁ := abs_le.mp (hbound v hv.1)
    have h₂ := abs_le.mp (hbound w hw)
    change |c.frame.proj z c.axis - (c.β + if s then 0 else c.ω)| ≤ 2 * R j + ε
    have hv₁ : c.frame.proj v c.axis ≤ c.β + c.ω := by
      change c.frame.proj v c.axis ≤ c.β + (if c.raised v then c.ω else 0) at hv'
      split at hv' <;> linarith [(h.width _ _ hc).1]
    have hw₁ : c.β < c.frame.proj w c.axis := by
      change ¬ c.frame.proj w c.axis ≤ c.β + (if c.raised w then c.ω else 0) at hw'
      split at hw' <;> linarith [(h.width _ _ hc).1]
    rw [abs_le]
    split <;> constructor <;> linarith [(h.width _ _ hc).1,(h.width _ _ hc).2]
  · change (if s then c.apices else ∅).card ≤ K
    split
    · exact h.quadrants _ _ hc
    · simp

end Budget

theorem data_accepts (R : Fin J → ℝ) {j : Fin J} {t : L.tests j}
    {O : Set (Space d)} {x : Space d} {l : Bool → Index d}
    (hω : 0 ≤ t.val.ω ∧ t.val.ω ≤ ε)
    (h : ∀ s, (L.data R ⟨j,t,s⟩).reads t.val.frame ε O N (l s))
    (hx : x ∈ L.W j) :
    t.val.accepts x ↔ ∀ s, x + scaled N (l s) ∈ O := by
  classical
  have ht := h true x hx
  have hf := h false x hx
  have he : (L.data R ⟨j,t,true⟩).raised t.val.frame x ↔ t.val.raised x := by
    simp [data,Request.raised,Cut.raised,Cut.quadrant,Cut.frame,Frame.axis,Frame.proj]
  have hn : ¬(L.data R ⟨j,t,false⟩).raised t.val.frame x := by simp [data,Request.raised]
  rw [he] at ht
  change t.val.frame.proj x t.val.axis ≤
    t.val.β + (if t.val.raised x then t.val.ω else 0) ↔ _
  simp only [data,ite_true,Bool.false_eq_true,ite_false,add_zero,Cut.frame,Frame.axis] at ht hf hn ⊢
  constructor
  · intro he s
    cases s
    · apply hf.2.1
      split at he <;> linarith
    · split at he
      · rename_i h
        exact ht.2.2 h (by linarith)
      · exact ht.2.1 (by linarith)
  · intro h
    split
    · exact (hf.1 (h false)).resolve_right hn
    · rename_i h'
      rw [add_zero]
      exact (ht.1 (h true)).resolve_right h'

end Plan
end RieszBases.Cuts
