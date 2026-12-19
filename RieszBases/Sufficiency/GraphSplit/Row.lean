module

public import RieszBases.Sufficiency.GraphSplit.Defs

@[expose] public section

/-!
# Concatenating nested families of tiles
-/
open Set MeasureTheory Filter
open scoped Pointwise

noncomputable section
namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P}

structure Row (B : Normal P) where
  n : ℕ
  Q : Fin n → Tile d
  pos : 0 < n
  inside : ∀ i, (interior (P ∩ (Q i).carrier)).Nonempty
  hits : ∀ i, (Q i).Hits B
  nested : ∀ i j : Fin n, i.val + 1 = j.val → (Q i).Nests P (Q j)
  separate : ∀ i j : Fin n, i ≠ j → Separated (Q i) (Q j)

namespace Row

variable (R S : Row B)

def budget := ∑ i, (R.Q i).size
def total (N : ℕ) := ∑ i, (R.Q i).cost P N
def Within (T : Tile d) := ∀ i, (R.Q i).carrier ⊆ T.carrier
def Small (ε : ℝ) := ∀ i, Metric.diam (R.Q i).carrier < ε

def last := R.Q ⟨R.n-1, Nat.sub_lt R.pos one_pos⟩
def first := R.Q ⟨0,R.pos⟩

theorem tolerance : ∃ η : ℝ, 0 < η ∧ ∀ S : Row B, S.Small η → R.last.Nests P S.first := by
  obtain ⟨η,hη,h⟩ := R.last.nests_small (R.inside _)
  exact ⟨η,hη,fun S hS => h _ (hS _)⟩

def append (h : R.last.Nests P S.first)
    (hs : ∀ i j, Separated (R.Q i) (S.Q j)) : Row B where
  n := R.n + S.n
  Q := Fin.append R.Q S.Q
  pos := Nat.add_pos_left R.pos _
  inside := Fin.addCases (fun i => by simpa using R.inside i) (fun i => by simpa using S.inside i)
  hits := Fin.addCases (fun i => by simpa using R.hits i) (fun i => by simpa using S.hits i)
  nested := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) <;>
      simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]
    · exact R.nested i j
    · intro he
      have hi : i = ⟨R.n-1, Nat.sub_lt R.pos one_pos⟩ := Fin.ext (by simp; omega)
      have hj : j = ⟨0,S.pos⟩ := Fin.ext (by simp; omega)
      rw [hi,hj]
      exact h
    · intro he; omega
    · intro he
      exact S.nested _ _ (by omega)
  separate := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact fun hn => R.separate i j (fun h => hn (by rw [h]))
    · exact fun _ => hs i j
    · exact fun _ => Disjoint.symm (hs j i)
    · exact fun hn => S.separate i j (fun h => hn (by rw [h]))

variable (h : R.last.Nests P S.first)
    (hs : ∀ i j, Separated (R.Q i) (S.Q j))

theorem append_budget : (R.append S h hs).budget = R.budget + S.budget := by
  change (∑ i, (Fin.append R.Q S.Q i).size) = R.budget + S.budget
  rw [Fin.sum_univ_add]
  simp [budget]

theorem append_total (N : ℕ) :
    (R.append S h hs).total N = R.total N + S.total N := by
  change (∑ i, (Fin.append R.Q S.Q i).cost P N) = R.total N + S.total N
  rw [Fin.sum_univ_add]
  simp [total]

theorem append_all (p : Tile d → Prop) (hR : ∀ i, p (R.Q i)) (hS : ∀ i, p (S.Q i)) :
    ∀ i, p ((R.append S h hs).Q i) := by
  exact Fin.addCases (fun i => by simpa [append] using hR i)
    (fun i => by simpa [append] using hS i)

end Row
end RieszBases.Construction.Subdivision
