module

public import RieszBases.Sufficiency.Geometry.PlanLaw

@[expose] public section

/-!
# Composable steps in the proof of sufficiency

A run tracks its initial and final remainders, a positive exterior
footprint, upper bounds on cut count and cost, and its exact signed
counting contribution. The footprint is only needed for steps which
test membership of P. Thus all resets have empty footprint.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace RieszBases.Construction

open Criterion Cuts

variable {d n m N K : ℕ} {a b c δ ε η : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S T U D D' : Set (Space d)}

structure Op (d : ℕ) where
  src : Set (Space d)
  dst : Set (Space d)
  t : Space d
  W : Set (Space d)
  tests : Finset (Cut d)
  check : Prop
  radius : ℝ

namespace Op

variable (o : Op d)

def V := {x ∈ o.W | ∀ q ∈ o.tests, q.accepts x}
def cost : ℝ := o.tests.card * o.radius ^ (d-1)
def amount (N : ℕ) := tcharge N o.t (o.src \ o.dst)
def out (P : Set (Space d)) (s : Bool) :=
  {z : Space d | o.check ∧ signed s z ∈ o.V \ P}

structure Legal (C : Centers B η) (a δ ε : ℝ) (K : ℕ) : Prop where
  meas : MeasurableSet o.dst
  window : ∀ x ∈ o.src, x + o.t ∈ o.W
  update : ∀ x, x ∈ o.dst ↔ x ∈ o.src ∧ x+o.t ∈ o.V ∧ (o.check → x + o.t ∈ P)
  away : o.check → o.W ⊆ C.away ∩ thicken P (5*a)
  radius : o.tests.Nonempty → δ ≤ o.radius
  near : o.tests.Nonempty → ∃ p, ∀ z ∈ o.W, Near o.radius z p
  feasible : o.tests.Nonempty → o.V.Nonempty
  width : ∀ q ∈ o.tests, 0 ≤ q.ω ∧ q.ω ≤ ε
  quadrants : ∀ q ∈ o.tests, q.apices.card ≤ K

theorem Legal.subset {o : Op d} (h : o.Legal C a δ ε K) : o.dst ⊆ o.src :=
  fun x hx => ((h.update x).mp hx).1

theorem amount_eq (hN : 0 < N) (hb : Bornology.IsBounded o.src) (hl : o.Legal C a δ ε K) :
    o.amount N = tcharge N o.t o.src - tcharge N o.t o.dst :=
  tcharge_sdiff hN _ hb hl.subset

end Op

def Separated (D D' : Set (Space d)) : Prop :=
  ∀ᵐ z ∂volume, ∀ s t : Bool, signed s z ∈ D → signed t z ∉ D'

structure Sequence (S T : Set (Space d)) (f : Fin n → Op d) : Prop where
  start : ∀ i, i.val = 0 → (f i).src = S
  next : ∀ i j, i.val + 1 = j.val → (f i).dst = (f j).src
  finish : ∀ i, i.val + 1 = n → (f i).dst = T

def Run (C : Centers B η) (a δ ε : ℝ) (K N : ℕ) (S T D : Set (Space d)) (k : ℕ) (c : ℝ)
    (z : Counts N d) : Prop :=
  ∃ (n : ℕ) (f : Fin n → Op d), 0 < n ∧ Sequence S T f ∧
    (∀ i, (f i).Legal C a δ ε K) ∧
    (∀ᵐ x ∂volume, ∀ i s, x ∈ (f i).out P s → signed s x ∈ D) ∧
    (∀ᵐ x ∂volume, ∀ i s j t, x ∈ (f i).out P s → x ∈ (f j).out P t → i = j ∧ s = t) ∧
    (∑ i, (f i).tests.card) ≤ k ∧ (∑ i, (f i).cost) ≤ c ∧
    ∑ i, (f i).amount N = z

theorem Sequence.append {f : Fin n → Op d} {g : Fin m → Op d}
    (hf : Sequence S T f) (hg : Sequence T U g) (hn : 0 < n) (hm : 0 < m) :
    Sequence S U (Fin.append f g) := by
  constructor
  · intro i
    refine Fin.addCases (m := n) (n := m) ?_ ?_ i
    · intro j hj
      rw [Fin.append_left]
      exact hf.start _ hj
    · intro j hj
      simp only [Fin.val_natAdd] at hj
      omega
  · intro i j
    refine Fin.addCases (m := n) (n := m) ?_ ?_ i <;>
      intro r <;> refine Fin.addCases (m := n) (n := m) ?_ ?_ j <;> intro s he
    · rw [Fin.append_left,Fin.append_left]
      exact hf.next _ _ he
    · rw [Fin.append_left,Fin.append_right]
      simp only [Fin.val_castAdd,Fin.val_natAdd] at he
      exact (hf.finish r (by omega)).trans (hg.start s (by omega)).symm
    · simp only [Fin.val_castAdd,Fin.val_natAdd] at he
      omega
    · rw [Fin.append_right,Fin.append_right]
      simp only [Fin.val_natAdd] at he
      exact hg.next r s (by omega)
  · intro i
    refine Fin.addCases (m := n) (n := m) ?_ ?_ i
    · intro j hj
      simp only [Fin.val_castAdd] at hj
      omega
    · intro j hj
      simp only [Fin.val_natAdd] at hj
      rw [Fin.append_right]
      exact hg.finish j (by omega)

namespace Run

variable {k k' : ℕ} {c' : ℝ} {z z' : Counts N d}

theorem single (o : Op d) (h : o.Legal C a δ ε K)
    (hf : ∀ᵐ x ∂volume, ∀ s, x ∈ o.out P s → signed s x ∈ D)
    (hs : ∀ᵐ x ∂volume, ∀ s t, x ∈ o.out P s → x ∈ o.out P t → s = t) (N : ℕ) :
    Run C a δ ε K N o.src o.dst D o.tests.card o.cost (o.amount N) := by
  refine ⟨1,fun _ => o,one_pos,⟨fun _ _ => rfl,fun i j h => by omega,fun _ _ => rfl⟩,
    fun _ => h,hf.mono fun _ hx _ => hx,?_,by simp,by simp,by simp⟩
  exact hs.mono fun _ hx _ s _ t h₁ h₂ => ⟨Subsingleton.elim _ _,hx s t h₁ h₂⟩

theorem enlarge (h : Run C a δ ε K N S T D k c z) (hD : D ⊆ D') (hk : k ≤ k') (hc : c ≤ c') :
    Run C a δ ε K N S T D' k' c' z := by
  obtain ⟨n,f,hn,hs,hl,hf,hsep,ht,hu,hz⟩ := h
  exact ⟨n,f,hn,hs,hl,hf.mono (fun x hx i s he => hD (hx i s he)),hsep,ht.trans hk,
    hu.trans hc,hz⟩

theorem append (h : Run C a δ ε K N S T D k c z)
    (h' : Run C a δ ε K N T U D' k' c' z') (hsep : Separated D D') :
    Run C a δ ε K N S U (D ∪ D') (k+k') (c+c') (z+z') := by
  obtain ⟨n,f,hn,hs,hl,hf,hdis,ht,hu,hz⟩ := h
  obtain ⟨m,g,hm,hs',hl',hg,hdis',ht',hu',hz'⟩ := h'
  refine ⟨n+m,Fin.append f g,by omega,hs.append hs' hn hm,?_,?_,?_,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (m := n) (n := m) ?_ ?_ i
    · intro j; rw [Fin.append_left]; exact hl j
    · intro j; rw [Fin.append_right]; exact hl' j
  · filter_upwards [hf,hg] with x hx hx' i
    refine Fin.addCases (m := n) (n := m) ?_ ?_ i
    · intro j s; rw [Fin.append_left]; exact fun he => Or.inl (hx _ s he)
    · intro j s; rw [Fin.append_right]; exact fun he => Or.inr (hx' _ s he)
  · filter_upwards [hf,hg,hdis,hdis',hsep] with x hx hx' hd hd' hne i s j t
    refine Fin.addCases (m := n) (n := m) ?_ ?_ i <;> intro r <;>
      refine Fin.addCases (m := n) (n := m) ?_ ?_ j <;> intro l <;>
      simp only [Fin.append_left,Fin.append_right] <;> intro h₁ h₂
    · obtain ⟨rfl,rfl⟩ := hd _ _ _ _ h₁ h₂
      exact ⟨rfl,rfl⟩
    · exact (hne _ _ (hx _ _ h₁) (hx' _ _ h₂)).elim
    · exact (hne _ _ (hx _ _ h₂) (hx' _ _ h₁)).elim
    · obtain ⟨rfl,rfl⟩ := hd' _ _ _ _ h₁ h₂
      exact ⟨rfl,rfl⟩
  · rw [Fin.sum_univ_add]
    simpa only [Fin.append_left,Fin.append_right] using add_le_add ht ht'
  · rw [Fin.sum_univ_add]
    simpa only [Fin.append_left,Fin.append_right] using add_le_add hu hu'
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,hz,hz']

end Run
end RieszBases.Construction
