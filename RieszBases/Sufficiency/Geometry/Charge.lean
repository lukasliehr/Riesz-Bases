module

public import RieszBases.Sufficiency.Geometry.Centering
public import RieszBases.Sufficiency.Relations.PatchBuilder
public import RieszBases.Sufficiency.Criterion.Patterns

@[expose] public section

/-!
# Periodic counts modulo rectangular step functions

All translations and reflections are applied to sets before taking their
counts. Equality of charges means their periodic counts differ by a
rectangular step function almost everywhere on the lattice cell.
-/

open Filter MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace RieszBases.Construction

open Criterion

variable {N d J : ℕ} {S T D : Set (Space d)}

/-- The subgroup killed by the equivalence in §4. -/
def gridSubgroup (N d : ℕ) : AddSubgroup (Space d → ℤ) where
  carrier := {f | ∃ (g : Fin d → Finset ℝ) (r : Space d → ℤ),
    (∀ x y, (∀ i, ∀ a ∈ g i, a ≤ x i ↔ a ≤ y i) → r x = r y) ∧
    f =ᵐ[volume.restrict (cube N d)] r}
  zero_mem' := ⟨fun _ => ∅,0,fun _ _ _ => rfl,Filter.EventuallyEq.rfl⟩
  add_mem' := by
    rintro f h ⟨a,p,hp,hf⟩ ⟨b,q,hq,hh⟩
    refine ⟨fun i => a i ∪ b i,p+q,fun x y h => ?_,hf.add hh⟩
    exact congrArg₂ (· + ·) (hp x y fun i c hc => h i _ (Finset.mem_union_left _ hc))
      (hq x y fun i c hc => h i _ (Finset.mem_union_right _ hc))
  neg_mem' := by
    rintro f ⟨a,p,hp,hf⟩
    exact ⟨a,-p,fun x y h => congrArg Neg.neg (hp x y h), hf.neg⟩

abbrev Counts (N d : ℕ) := (Space d → ℤ) ⧸ gridSubgroup N d

def periodize (N : ℕ) (S : Set (Space d)) (y : Space d) : ℤ := (fibre N S y).ncard

def countClass (N d : ℕ) : (Space d → ℤ) →+ Counts N d :=
  QuotientAddGroup.mk' (gridSubgroup N d)

def charge (N : ℕ) (S : Set (Space d)) : Counts N d := countClass N d (periodize N S)

def tcharge (N : ℕ) (t : Space d) (S : Set (Space d)) : Counts N d :=
  charge N (move t S) + charge N (-(move t S))

def changeCost (N : ℕ) (t : Space d) (S : Set (Space d)) : Counts N d :=
  tcharge N t S - tcharge N 0 S

theorem countClass_zero {f : Space d → ℤ} :
    countClass N d f = 0 ↔
      ∃ (g : Fin d → Finset ℝ) (r : Space d → ℤ),
        (∀ x y, (∀ i, ∀ a ∈ g i, a ≤ x i ↔ a ≤ y i) → r x = r y) ∧
        f =ᵐ[volume.restrict (cube N d)] r :=
  QuotientAddGroup.eq_zero_iff f

theorem countClass_congr {f g : Space d → ℤ}
    (h : f =ᵐ[volume.restrict (cube N d)] g) : countClass N d f = countClass N d g := by
  rw [← sub_eq_zero,← map_sub,countClass_zero]
  refine ⟨fun _ => ∅,0,fun _ _ _ => rfl,?_⟩
  filter_upwards [h] with y hy
  rw [Pi.sub_apply,hy,sub_self]; rfl

theorem ae_lattice (N : ℕ) {p : Space d → Prop} (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ y ∂volume, ∀ m : Index d, p (y + scaled N m) :=
  ae_all_iff.mpr fun m => (measurePreserving_add_right volume (scaled N m)).quasiMeasurePreserving.ae hp

theorem charge_congr (N : ℕ) (h : S =ᵐ[volume] T) : charge N S = charge N T := by
  apply countClass_congr
  apply ae_restrict_of_ae
  filter_upwards [ae_lattice N h] with y hy
  have he : fibre N S y = fibre N T y := Set.ext fun m => iff_of_eq (hy m)
  rw [periodize,periodize,he]

theorem charge_empty (N d : ℕ) : charge N (∅ : Set (Space d)) = 0 := by
  have he : periodize N (∅ : Set (Space d)) = 0 := by
    funext y
    simp [periodize,fibre]
  rw [charge,he,map_zero]

theorem charge_union (hN : 0 < N) (hs : Bornology.IsBounded S) (ht : Bornology.IsBounded T)
    (h : ∀ᵐ x ∂volume, x ∈ S → x ∉ T) :
    charge N (S ∪ T) = charge N S + charge N T := by
  rw [charge,charge,charge,← map_add]
  apply countClass_congr
  apply ae_restrict_of_ae
  filter_upwards [ae_lattice N h] with y hy
  have hd : Disjoint (fibre N S y) (fibre N T y) :=
    Set.disjoint_left.mpr fun m hm => hy m hm
  have he : fibre N (S ∪ T) y = fibre N S y ∪ fibre N T y := rfl
  simp only [periodize,he, Set.ncard_union_eq hd (fibre_finite hN hs y)
    (fibre_finite hN ht y), Pi.add_apply,Nat.cast_add]

theorem charge_sdiff (hN : 0 < N) (hs : Bornology.IsBounded S) (ht : T ⊆ S) :
    charge N (S \ T) = charge N S - charge N T := by
  rw [eq_sub_iff_add_eq,← charge_union hN (hs.subset sdiff_subset) (hs.subset ht)
    (ae_of_all _ fun _ h => h.2),sdiff_union_of_subset ht]

theorem bounded_move (t : Space d) (hs : Bornology.IsBounded S) :
    Bornology.IsBounded (move t S) := by
  refine ((Bornology.isBounded_singleton (x := t)).add hs).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,rfl,_,hx,rfl⟩

theorem move_zero (S : Set (Space d)) : move 0 S = S := by simp [move]

theorem move_move (s t : Space d) (S : Set (Space d)) :
    move s (move t S) = move (s+t) S := by
  ext x
  rw [mem_move,mem_move,mem_move,sub_sub]

theorem move_neg (t : Space d) (S : Set (Space d)) : -(move t S) = move (-t) (-S) := by
  ext x
  change -x ∈ move t S ↔ _
  rw [mem_move,mem_move]
  change -x-t ∈ S ↔ -(x - -t) ∈ S
  rw [sub_neg_eq_add,neg_add,sub_eq_add_neg]

theorem tcharge_zero (N : ℕ) (S : Set (Space d)) :
    tcharge N 0 S = charge N S + charge N (-S) := by rw [tcharge,move_zero]

theorem tcharge_moved (N : ℕ) (s t : Space d) (S : Set (Space d)) :
    tcharge N s (move t S) = tcharge N (s+t) S := by rw [tcharge,move_move,tcharge]

theorem tcharge_sdiff (hN : 0 < N) (t : Space d) (hs : Bornology.IsBounded S) (ht : T ⊆ S) :
    tcharge N t (S \ T) = tcharge N t S - tcharge N t T := by
  have h : move t T ⊆ move t S := image_mono ht
  have hd : move t (S \ T) = move t S \ move t T := by
    ext x; simp [mem_move]
  have hneg : -(move t S \ move t T) = -(move t S) \ -(move t T) := by ext; rfl
  have hneg' : -(move t T) ⊆ -(move t S) := fun _ h' => h h'
  rw [tcharge,tcharge,tcharge,hd,hneg,charge_sdiff hN (bounded_move t hs) h,
    charge_sdiff hN (bounded_move t hs).neg hneg',sub_add_sub_comm]

theorem periodic_charge (N : ℕ) (m : Index d) (S : Set (Space d)) :
    charge N (move (scaled N m) S) = charge N S := by
  have he : periodize N (move (scaled N m) S) = periodize N S := by
    funext y
    have hh : fibre N (move (scaled N m) S) y = (fun k => k + m) '' (fibre N S y) := by
      ext k
      simp only [fibre,Set.mem_ofPred,mem_move,mem_image]
      constructor
      · intro h
        exact ⟨k-m,by rw [show scaled N (k-m) = scaled N k - scaled N m from
          map_sub (Relations.latticeMap N) k m,← add_sub_assoc]; exact h,sub_add_cancel _ _⟩
      · rintro ⟨l,h,rfl⟩
        rwa [Relations.scaled_add,← add_assoc,add_sub_cancel_right]
    rw [periodize,periodize,hh,Set.ncard_image_of_injective _ (fun _ _ h => add_right_cancel h)]
  rw [charge,charge,he]

theorem periodic_tcharge (N : ℕ) (m : Index d) (t : Space d) (S : Set (Space d)) :
    tcharge N (t + scaled N m) S = tcharge N t S := by
  rw [tcharge,tcharge,add_comm t,← move_move,move_neg,← Relations.scaled_neg,
    periodic_charge,periodic_charge]

end RieszBases.Construction
