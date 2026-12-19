module

public import RieszBases.Sufficiency.Cuts.Frames
public import RieszBases.Sufficiency.Cuts.Packing

@[expose] public section

/-!
# From a total budget to programmed windows
-/
open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d K n : ℕ} {a η θ h ε τ δ : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S T : State d} {f : Frame d} {b : Bounds d}
    {M : Bank C a}

theorem frames_done {I : Frame d → Type} [∀ f, Fintype (I f)]
    (D : ∀ f, I f → Request d) (tile : ∀ f, I f → Tile f a)
    (rank : ∀ f, I f → ℕ)
    (hL : Limits a δ τ ε K N)
    (hd : ∀ f i, (D f i).Small f ε δ K)
    (hq : ∀ f i, 8 * (D f i).R ≤ (tile f i).side)
    (hi : ∀ f, Function.Injective (rank f))
    (hsep : ∀ f i j, rank f i < rank f j → (tile f i).separated (tile f j))
    (hn : ∀ f, Fintype.card (I f) ≤ 2*K)
    (M : Bank C a)
    (hbudget : (Fintype.card (Frame d) : ℝ) * cap K τ (2*K) ≤ a/2)
    (c : ℝ) (hc : 0 < c) (hc' : c ≤ a/2) :
    ∃ T, Reach C a T ∧ T.U = cube0 d c ∧
      (∀ g, Blank (M.port g 4) T) ∧ ∀ f i, (D f i).Stored M T (tile f i) ε N := by
  classical
  obtain ⟨S,b,hr,he,hb,hf,hstore⟩ :=
    write_frames D tile rank hL hd hq hi hsep hn M Finset.univ (by simpa using hbudget)
  simp only [Finset.card_univ] at hb
  have hbox : InBox b (a/2) a := fun i j => ⟨by linarith [(hb i j).1],(hb i j).2⟩
  obtain ⟨T,b',ht,he',_,hall,hg,hw⟩ :=
    trim_frames M hr he hbox (fun f v h => hf f v (.inr h)) c hc hc' Finset.univ
  refine ⟨T,ht,?_,?_,?_⟩
  · have eq : b' = fun _ _ => c := by
      funext i s
      exact hall (i,fun _ => s) (Finset.mem_univ _)
    rw [he',eq,Bounds.cube]
  · intro g x hx ho
    apply hf g 4 (.inr (by decide)) x hx
    by_contra h
    have := (hw _ _ _ hx ho h).2
    contradiction
  · intro f i
    refine (hstore f (Finset.mem_univ _) i).mono _ hg ?_
    intro x hx ht
    by_contra h
    have := (hw _ _ _ hx.1 ht h).2
    contradiction

theorem packed_tiles (hd : 3 ≤ d) (ha : 0 < a) {I : Type} [Fintype I] (f : Frame d)
    (D : I → Request d) (hp : ∀ i, 0 < (D i).R)
    (hb : 2 * ∑ i, (D i).R ^ (d-1) ≤ (a/16) ^ (d-1)) :
    ∃ (tile : I → Tile f a) (rank : I → ℕ), Function.Injective rank ∧
      (∀ i, 8 * (D i).R ≤ (tile i).side) ∧
      ∀ i j, rank i < rank j → (tile i).separated (tile j) := by
  classical
  let X := {i : Fin d // i ≠ f.axis}
  have hx : Fintype.card X = d-1 := by
    change Fintype.card {i : Fin d // ¬i = f.axis} = _
    rw [Fintype.card_subtype_compl (fun i : Fin d => i = f.axis)]
    simp
  let rank := fun i => (Fintype.equivFin I i).val
  have hi : Function.Injective rank := Fin.val_injective.comp (Fintype.equivFin I).injective
  obtain ⟨l,u,hl,hu,hsep⟩ := Packing.packed X ha (by rw [hx];omega)
    rank hi (fun i => (D i).R) hp (by rw [hx]; exact hb)
  let corner := fun i (k : Fin d) => if h : k ≠ f.axis then u i ⟨k,h⟩ else 0
  let tile : I → Tile f a := fun i =>
    { side := l i
      corner := corner i
      positive := lt_of_lt_of_le (by linarith [hp i]) (hl i).1
      small := (hl i).2
      interval := fun k h => by simpa [corner,h] using hu i ⟨k,h⟩ }
  refine ⟨tile,rank,hi,fun i => (hl i).1,fun i j h => ?_⟩
  obtain ⟨k,hk⟩ := hsep _ _ h
  exact ⟨k,k.property,by simpa [tile,corner,k.property] using hk⟩

theorem program_budget (ha : 0 < a) (hδ : 0 < δ) (d K : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ (Fintype.card (Frame d) : ℝ) * cap K τ (2*K) ≤ a/2 ∧
      ∀ (N : ℕ) (ε : ℝ), 0 < N → 1 / (N : ℝ) ≤ τ →
        0 ≤ ε → ε ≤ τ → Limits a δ τ ε K N := by
  let A := (3*K+3 : ℝ) ^ (2*K)
  let F : ℝ := Fintype.card (Frame d)
  let τ := min δ (a/2 / ((F + 1) * A))
  have hf : 0 ≤ F := by unfold F; positivity
  have hA : 0 < A := by unfold A; positivity
  have ht : 0 < τ := by unfold τ; positivity
  have h : (F+1) * A * τ ≤ a/2 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have he : cap K τ (2*K) = A * τ := rfl
  have hp := mul_pos hA ht
  change ∃ τ : ℝ, 0 < τ ∧ F * cap K τ (2*K) ≤ a/2 ∧ _
  refine ⟨τ,ht,by rw [he]; nlinarith,fun N ε hN hm hw hu =>
    ⟨hN,ht,hm,min_le_left _ _,⟨hw,hu⟩,?_⟩⟩
  rw [he]
  nlinarith [mul_nonneg hf hp.le]

end RieszBases.Cuts
