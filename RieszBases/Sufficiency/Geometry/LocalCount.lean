module

public import RieszBases.Sufficiency.Geometry.Incidence

@[expose] public section

/-!
# Local constancy of the translated count

For a fixed point away from double walls, the translates containing a
boundary point occur in pairs. The partner map on the finite translation
list is an involution. This gives neighborhood constancy of the sum
including the value on the wall itself.
-/

open Filter Topology Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Normal

open Criterion

variable {d : ℕ} {P V : Set (Space d)} {x y u s t : Space d}
  {T : Finset (Space d)} (B : Normal P)

/-- Whenever a wall is met, its opposite translate belongs to the family. -/
def ClosedOn (T : Finset (Space d)) (V : Set (Space d)) : Prop :=
  ∀ t ∈ T, ∀ n ∈ B.D, ∀ x ∈ V, x+t ∈ wall P n → t + B.jump n ∈ T

def Good (T : Finset (Space d)) (x : Space d) : Prop :=
  ∀ t ∈ T, B.Regular (x+t)

def Partner (x t s : Space d) : Prop :=
  (s = t ∧ ∀ u ∈ B.D, x+t ∉ wall P u) ∨
    ∃ u ∈ B.D, x+t ∈ wall P u ∧ s = t + B.jump u

def total (P : Set (Space d)) (T : Finset (Space d)) (x : Space d) : ℤ :=
  ∑ t ∈ T, multiplicity P (x+t)

variable {B}

theorem Partner.symm (h : B.Partner x t s) : B.Partner x s t := by
  rcases h with ⟨rfl,h⟩ | ⟨u,hu,hw,rfl⟩
  · exact Or.inl ⟨rfl,h⟩
  · refine Or.inr ⟨-u,B.neg _ hu,?_,?_⟩
    · rw [← add_assoc]
      exact (B.jump_spec hu _).mp hw
    · rw [B.jump_neg hu,add_neg_cancel_right]

theorem Partner.unique {r : Space d} (h : B.Partner x t s) (h' : B.Partner x t r)
    (hr : B.Regular (x+t)) : s = r := by
  rcases h with ⟨rfl,h⟩ | ⟨u,hu,hw,rfl⟩ <;> rcases h' with ⟨rfl,h'⟩ | ⟨v,hv,hw',rfl⟩
  · rfl
  · exact (h v hv hw').elim
  · exact (h' u hu hw).elim
  · rw [hr u hu v hv hw.2 hw'.2]

theorem local_off_wall (B : Normal P) (h : ∀ u ∈ B.D, x ∉ wall P u) :
    ∀ᶠ z in 𝓝 x, multiplicity P z = multiplicity P x := by
  classical
  by_cases hx : x ∈ P
  · have hi : x ∈ interior P := by
      by_contra hn
      obtain ⟨u,hu,he⟩ := B.exists_wall hx hn
      exact h _ hu he
    filter_upwards [isOpen_interior.mem_nhds hi] with z hz
    simp [multiplicity,hi,hx,hz,interior_subset hz]
  · have hi : x ∉ interior P := fun e => hx (interior_subset e)
    filter_upwards [B.compact.isClosed.isOpen_compl.mem_nhds hx] with z hz
    have hh : z ∉ interior P := fun e => hz (interior_subset e)
    simp [multiplicity,hi,hx,hh,show z ∉ P from hz]

theorem Partner.near (h : B.Partner x t s) (hr : B.Regular (x+t))
    (hr' : B.Regular (x+s)) :
    ∀ᶠ z in 𝓝 x, multiplicity P (z+t) + multiplicity P (z+s) =
      multiplicity P (x+t) + multiplicity P (x+s) := by
  have hc : Continuous fun z : Space d => z+t := by fun_prop
  rcases h with ⟨rfl,h⟩ | ⟨u,hu,hw,rfl⟩
  · filter_upwards [(hc.tendsto x).eventually (B.local_off_wall h)] with z hz
    rw [hz]
  · rw [← add_assoc] at hr'
    have hh := B.local_cancel hu hw hr hr'
    filter_upwards [(hc.tendsto x).eventually hh] with z hz
    rw [← add_assoc z t,← add_assoc x t,hz,hh.self_of_nhds]

theorem ClosedOn.partner (h : B.ClosedOn T V) (hx : x ∈ V) (t : Space d) (ht : t ∈ T) :
    ∃ s ∈ T, B.Partner x t s := by
  by_cases he : ∃ u ∈ B.D, x+t ∈ wall P u
  · obtain ⟨u,hu,hw⟩ := he
    exact ⟨_,h t ht u hu _ hx hw,Or.inr ⟨u,hu,hw,rfl⟩⟩
  · push Not at he
    exact ⟨t,ht,Or.inl ⟨rfl,he⟩⟩

theorem ClosedOn.local_total (h : B.ClosedOn T V) (hx : x ∈ V) (hr : B.Good T x) :
    ∀ᶠ z in 𝓝 x, total P T z = total P T x := by
  classical
  choose f hf hp using fun t : T => h.partner hx t t.property
  let g : T → T := fun t => ⟨f t,hf t⟩
  have hg (t : T) : B.Partner x t (g t) := hp t
  have hinv : Function.Involutive g :=
    fun t => Subtype.ext ((hg (g t)).unique (hg t).symm (hr _ (g t).property))
  let e : T ≃ T := ⟨g,g,hinv,hinv⟩
  have sum (z : Space d) : (∑ t : T, multiplicity P (z+t)) = total P T z := by
    rw [total]
    exact Finset.sum_coe_sort T (fun t => multiplicity P (z+t))
  have reindex (z : Space d) :
      ∑ t : T, multiplicity P (z + (g t : Space d)) = total P T z := by
    exact (Equiv.sum_comp e (fun t : T => multiplicity P (z+t))).trans (sum z)
  have he : ∀ᶠ z in 𝓝 x, ∀ t : T,
      multiplicity P (z+t) + multiplicity P (z+(g t : Space d)) =
      multiplicity P (x+t) + multiplicity P (x+(g t : Space d)) := by
    rw [eventually_all]
    exact fun t => (hg t).near (hr _ t.property) (hr _ (g t).property)
  filter_upwards [he] with z hz
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => hz t)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,reindex,reindex] at hsum
  linarith [sum z,sum x]

end RieszBases.Construction.Normal
