module

public import RieszBases.Sufficiency.Folding.Cube
public import RieszBases.Sufficiency.Folding.Induction

@[expose] public section

/-!
# Dimension induction on a common rectangular grid
-/
open Set MeasureTheory

noncomputable section
namespace RieszBases.Folding

abbrev Grid (d : ℕ) := Fin d → Finset U

variable {d : ℕ}

def OnGrid (g : Grid d) (S : Set (Cube d)) : Prop :=
  ∀ x y, (∀ i, cuts (g i) (x i) = cuts (g i) (y i)) → (x ∈ S ↔ y ∈ S)

abbrev Label (g : Grid d) := (i : Fin d) → (g i) → Prop

def label (g : Grid d) (x : Cube d) : Label g := fun i p => p.val ≤ x i

theorem label_eq (g : Grid d) (x y : Cube d) :
    label g x = label g y ↔ ∀ i, cuts (g i) (x i) = cuts (g i) (y i) := by
  constructor
  · intro h i
    ext p
    by_cases hp : p ∈ g i
    · have he : (p ≤ x i) = (p ≤ y i) := congrFun (congrFun h i) ⟨p,hp⟩
      simp only [cuts,Finset.mem_filter,he]
    · simp [cuts,hp]
  · intro h
    funext i p
    have := Finset.ext_iff.mp (h i) p.val
    simpa [label,cuts,p.property] using propext this

theorem onGrid_label (g : Grid d) (D : Set (Label g)) : OnGrid g (label g ⁻¹' D) := by
  intro x y he
  rw [Set.mem_preimage,Set.mem_preimage,(label_eq _ _ _).mpr he]

def origin (d : ℕ) : Cube d := fun _ => ⟨0,le_rfl,zero_lt_one⟩

def representative (g : Grid d) (k : Label g) : Cube d :=
  @Function.invFun _ _ ⟨origin d⟩ (label g) k

theorem label_representative (g : Grid d) (x : Cube d) :
    label g (representative g (label g x)) = label g x := by
  have : Nonempty (Cube d) := ⟨origin d⟩
  exact Function.invFun_eq (Set.mem_range_self x)

theorem split_cons (t : U) (x : Cube d) :
    splitCube d (Fin.cons t x) = (t,x) := by
  simp [splitCube_apply]

def tailGrid (g : Grid (d+1)) : Grid d := fun i => g i.succ

def piece (g : Grid (d+1)) (S : Set (Cube (d+1))) (k : Label (tailGrid g)) : Set U :=
  {t | Fin.cons t (representative (tailGrid g) k) ∈ S}

theorem piece_step {g : Grid (d+1)} {S : Set (Cube (d+1))}
    (h : OnGrid g S) (k : Label (tailGrid g)) : IsStep (piece g S k) := by
  refine ⟨g 0,fun t u he => h (Fin.cons t _) (Fin.cons u _) ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa
  | succ i => simp

theorem grid_fibres {g : Grid (d+1)} {S : Set (Cube (d+1))}
    (h : OnGrid g S) :
    splitCube d ⁻¹' fibres (label (tailGrid g)) (piece g S) = S := by
  ext x
  rw [Set.mem_preimage,splitCube_apply]
  apply h
  have he := (label_eq _ _ _).mp (label_representative (tailGrid g) (fun i => x i.succ))
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simpa [tailGrid] using he i

abbrev CubeBasis (S : Set (Cube d)) (Γ : Set (Freq d)) :=
  IsRieszFamily ((cubeMeasure d).restrict S) (fun n : Γ => wave n)

theorem grid_coherent (d : ℕ) (g : Grid d) {J : Type} [Fintype J] (S : J → Set (Cube d))
    (h : ∀ i, OnGrid g (S i)) :
    (∀ i, MeasurableSet (S i)) ∧ ∃ Γ : J → Set (Freq d),
      (∀ i, CubeBasis (S i) (Γ i)) ∧ ∀ i j, S i ⊆ S j → Γ i ⊆ Γ j := by
  classical
  induction d generalizing J with
  | zero =>
    have he (T : Set (Cube 0)) (h : T.Nonempty) : T = Set.univ := by
      obtain ⟨x,hx⟩ := h
      exact Set.eq_univ_of_forall (fun y => (Subsingleton.elim x y) ▸ hx)
    refine ⟨fun i => (Set.toFinite _).measurableSet,
      fun i => if (S i).Nonempty then Set.univ else ∅, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · rename_i h
        unfold CubeBasis
        rw [he _ h,Measure.restrict_univ]
        exact cube_full.comp_equiv (Equiv.Set.univ _)
      · rename_i h
        unfold CubeBasis
        rw [Set.not_nonempty_iff_eq_empty.mp h,Measure.restrict_empty]
        exact ⟨inferInstance, by simp, fun f _ _ => by simp [Filter.EventuallyEq],
          1,1,one_pos,le_rfl,fun s c => by simp [Subsingleton.elim s ∅]⟩
    · intro i j h
      by_cases hi : (S i).Nonempty
      · simp [hi,hi.mono h]
      · simp [hi]
  | succ d ih =>
    let B := label (tailGrid g)
    let T := fun i => piece g (S i)
    obtain ⟨hm,A,hA,hsub⟩ := ih (tailGrid g) (fun D : Set (Label (tailGrid g)) => B ⁻¹' D)
      (onGrid_label _)
    have hmono : Monotone A := fun _ _ h => hsub _ _ (Set.preimage_mono h)
    have hT (i k) : IsStep (T i k) := piece_step (h i) k
    obtain ⟨Γ,hΓ,hinc⟩ := step_coherent axis_full cube_full.memLp hm hA hmono hT
    refine ⟨fun i => ?_,fun i => (splitFreq d).symm '' Γ i,fun i => ?_,?_⟩
    · rw [← grid_fibres (h i)]
      exact (measurable_fibres hm (fun k => (hT i k).measurable)).preimage
        (splitCube d).measurable
    · apply on_image (splitFreq d).symm.injective
      rw [← grid_fibres (h i),← split_transfer]
      simpa using hΓ i
    · intro i j hij
      exact Set.image_mono (hinc i j (fun _ _ hp => hij hp))

end RieszBases.Folding
