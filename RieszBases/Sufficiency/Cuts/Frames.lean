module

public import RieszBases.Sufficiency.Cuts.Group

@[expose] public section

/-!
# All orientations and the final trimming
-/
open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d K n : ℕ} {a η θ h ε τ δ : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S T : State d} {f : Frame d} {b : Bounds d}
    {M : Bank C a}

theorem Blank.start (p : Site C a f) : Blank p (State.start d a) := by
  intro x hx ho
  exact (p.chart hx).mp (by simpa [State.occupied,State.start] using ho)

theorem write_frames {I : Frame d → Type} [∀ f, Fintype (I f)]
    (D : ∀ f, I f → Request d) (tile : ∀ f, I f → Tile f a)
    (rank : ∀ f, I f → ℕ)
    (hL : Limits a δ τ ε K N)
    (hd : ∀ f i, (D f i).Small f ε δ K)
    (hq : ∀ f i, 8 * (D f i).R ≤ (tile f i).side)
    (hi : ∀ f, Function.Injective (rank f))
    (hsep : ∀ f i j, rank f i < rank f j → (tile f i).separated (tile f j))
    (hn : ∀ f, Fintype.card (I f) ≤ 2*K)
    (M : Bank C a)
    (s : Finset (Frame d)) (hbudget : s.card * cap K τ (2*K) ≤ a/2) :
    ∃ T b, Reach C a T ∧ T.U = Bounds.region b ∧ InBox b (a - s.card * cap K τ (2*K)) a ∧
      (∀ g v, (g ∉ s ∨ 2 < v.val) → Blank (M.port g v) T) ∧
      ∀ f ∈ s, ∀ i, (D f i).Stored M T (tile f i) ε N := by
  classical
  have hc : 0 ≤ cap K τ (2*K) := hL.tau.le.trans (hL.tau_le _)
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨State.start d a,fun _ _ => a,.start,(Bounds.cube d a).symm,?_,
      fun _ _ _ => Blank.start _,by simp⟩
    simp [InBox]
  | @insert f s hf ih =>
    rw [Finset.card_insert_of_notMem hf,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hbudget ⊢
    obtain ⟨U,b,hr,he,hb,hfree,hstored⟩ := ih (by linarith)
    have hbound : InBox b (a/2) a := fun i j =>
      ⟨by linarith [(hb i j).1],(hb i j).2⟩
    obtain ⟨T,θ,ht,hθ,hθ',he',hg,hw,hh⟩ := write_group (D f) (tile f) (rank f)
      hL (hd f) (hq f) (hi f) (hsep f) hr he hbound
      (M := M) (fun u => hfree f u (.inl hf)) (hn f)
    refine ⟨T,b.lower f θ,ht,he',?_,?_,?_⟩
    · intro i j
      unfold Bounds.lower
      have ⟨hu,hl⟩ := hb i j
      split <;> constructor <;> linarith
    · intro g v ha x hx hx'
      refine hfree g v (ha.imp_left fun hn h => hn (Finset.mem_insert_of_mem h)) x hx ?_
      by_contra hn
      obtain ⟨rfl,hv⟩ := hw _ _ _ hx hx' hn
      exact ha.elim (fun h => h (Finset.mem_insert_self _ _)) (not_lt.mpr hv)
    · intro g hmem i
      rcases Finset.mem_insert.mp hmem with rfl | hs
      · exact hh i
      refine (hstored g hs i).mono _ hg ?_
      intro x hx ht
      by_contra h
      obtain ⟨rfl,_⟩ := hw _ _ _ hx.1 ht h
      exact hf hs

/-- Trimming over fresh sites can be done in arbitrary order, without
touching previously used or reserved sites. -/
theorem trim_frames (M : Bank C a) (hS : Reach C a S)
    (he : S.U = b.region) (hb : InBox b (a/2) a)
    (hf : ∀ f v, 2 < v.val → Blank (M.port f v) S)
    (c : ℝ) (hc : 0 < c) (hc' : c ≤ a/2)
    (s : Finset (Frame d)) :
    ∃ T b', Reach C a T ∧ T.U = Bounds.region b' ∧ InBox b' c a ∧
      (∀ f ∈ s, b'.side f = c) ∧ S.occupied P ⊆ T.occupied P ∧
      ChangedOnly M S T (fun g v _ => g ∈ s ∧ v = 3) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨S,b,hS,he,fun i j => ⟨hc'.trans (hb i j).1,(hb i j).2⟩,by simp,
      Set.Subset.rfl,fun _ _ _ _ ht hs => (hs ht).elim⟩
  | @insert f s hn ih =>
    obtain ⟨U,b',hu,he',hb',hall,hg,hw⟩ := ih
    let θ := b'.side f - c
    let y := fun _ : Fin d => (0 : ℝ)
    have hp : 0 ≤ θ := sub_nonneg.mpr (hb' f.axis f.sign).1
    have ha : 0 ≤ a := by linarith
    have hslide : Slide U b' f a θ y :=
      ⟨he'.subset,fun i j => ⟨hc.le.trans (hb' i j).1,(hb' i j).2⟩,
        ⟨hp,sub_le_self _ hc.le⟩, fun _ _ => by simp [y,ha]⟩
    have clear : Blank (M.port f 3) U := by
      intro x hx hx'
      apply hf f 3 (by decide) x hx
      by_contra h
      exact hn (hw _ _ _ hx hx' h).1
    let p := M.port f 3
    let T := Slide.after p U b' y θ
    have hvalue (i j) : b'.lower f θ i j =
        if i = f.axis ∧ j = f.sign then c else b' i j := by
      unfold Bounds.lower
      split
      · rename_i h
        rw [h.1,h.2]
        unfold θ Bounds.side
        ring
      · rfl
    refine ⟨T,b'.lower f θ,hslide.reach p hu,?_,?_,?_,hg.trans (Slide.grow p),?_⟩
    · rw [Bounds.lower_region _ _ hp]
      exact hslide.flatten p (fun _ hx => he'.symm ▸ hx.1) clear
    · intro i j
      rw [hvalue]
      split
      · exact ⟨le_rfl,by linarith⟩
      · exact hb' _ _
    · intro g hmem
      rw [Bounds.side,hvalue]
      rcases Finset.mem_insert.mp hmem with rfl | hs
      · simp
      · split
        · rfl
        · exact hall g hs
    · exact (hw.mono (W := fun g v _ => g ∈ insert f s ∧ v = 3)
        (fun _ _ _ h => ⟨Finset.mem_insert_of_mem h.1,h.2⟩)).trans
        ((hslide.changes (M := M) 3).mono (by
          rintro _ _ _ ⟨rfl,rfl,_⟩
          exact ⟨Finset.mem_insert_self _ _,rfl⟩))

end RieszBases.Cuts
