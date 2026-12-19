module

public import RieszBases.Sufficiency.Cuts.Limits

@[expose] public section

/-!
# Programming all the tiles of one orientation
-/
open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d K n : ℕ} {a η θ h ε τ δ : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S T : State d} {f : Frame d} {b : Bounds d}
    {M : Bank C a} {q : Tile f a}

def Blank (p : Site C a f) (S : State d) :=
  ∀ x, p.atSite x → x ∈ S.occupied P → f.height x ≤ 0

def Free (M : Bank C a) (S : State d) (f : Frame d) :=
  ∀ u, Blank (M.port f u) S

def Work (M : Bank C a) (f : Frame d) (S T : State d) :=
  ChangedOnly M S T (fun g v _ => g = f ∧ v.val ≤ 2)

section
variable {I : Type} [Fintype I] (D : I → Request d) (tile : I → Tile f a)
    (rank : I → ℕ)

omit [Fintype I] in
theorem write_tiles (hL : Limits a δ τ ε K N)
    (hd : ∀ i, (D i).Small f ε δ K)
    (hq : ∀ i, 8 * (D i).R ≤ (tile i).side)
    (hi : Function.Injective rank)
    (hsep : ∀ i j, rank i < rank j → (tile i).separated (tile j))
    (hS : Profile M f b 0 S) (hc : Blank (M.port f 1) S)
    (s : Finset I) (hn : s.card ≤ 2*K) :
    ∃ T θ, Profile M f b θ T ∧ θ ≤ cap K τ s.card ∧ S.occupied P ⊆ T.occupied P ∧
      ChangedOnly M S T (fun g v x => ∃ i ∈ s, footprint M (tile i) g v x) ∧
      ∀ i ∈ s, (D i).Stored M T (tile i) ε N := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · refine ⟨S,0,hS,hL.tau.le.trans (hL.tau_le _),Set.Subset.rfl,
        fun _ _ _ _ ht hs => (hs ht).elim,?_⟩
      simp [h]
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s rank h
    have hs := Finset.card_erase_add_one hj
    have hprev (i) (he : i ∈ s.erase j) : (tile i).separated (tile j) := by
      obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp he
      exact hsep i j (lt_of_le_of_ne (hmax _ hi') (fun h => hne (hi h)))
    obtain ⟨U,θ,hu,hθ,hg,hw,hh⟩ := ih _ (Finset.erase_ssubset hj) (by omega)
    have hclear : Clear M U (tile j) := by
      intro x hx h'
      by_cases h : x ∈ S.occupied P
      · exact hc x hx.1 h
      obtain ⟨i,hi,_,⟨he,_⟩|⟨_,he⟩⟩ := hw _ _ _ hx.1 h' h
      · contradiction
      exact ((tile j).mirror.excludes _ ((tile i).flip _ (hprev i hi)) hx he).elim
    obtain ⟨T,θ',ht,hθ',hgt,hwt,hht⟩ := hL.store _ (hd j) (hq j) hu hclear hθ (by omega)
    rw [hs] at hθ'
    refine ⟨T,θ',ht,hθ',hg.trans hgt,?_,?_⟩
    · exact (hw.mono (W := fun g v x => ∃ i ∈ s, footprint M (tile i) g v x)
        (by rintro _ _ _ ⟨i,hi,h⟩; exact ⟨i,Finset.mem_of_mem_erase hi,h⟩)).trans
        (hwt.mono fun _ _ _ h => ⟨j,hj,h⟩)
    · intro i hi'
      by_cases he : i = j
      · subst i; exact hht
      have h' := Finset.mem_erase.mpr ⟨he,hi'⟩
      exact (hh i h').mono _ hgt fun _ hx => footprint_old hwt (hprev i h') hx


theorem write_group (hL : Limits a δ τ ε K N)
    (hd : ∀ i, (D i).Small f ε δ K)
    (hq : ∀ i, 8 * (D i).R ≤ (tile i).side)
    (hi : Function.Injective rank)
    (hsep : ∀ i j, rank i < rank j → (tile i).separated (tile j))
    (hr : Reach C a S) (he : S.U = b.region) (hb : InBox b (a/2) a)
    (hf : Free M S f) (hn : Fintype.card I ≤ 2*K) :
    ∃ T θ, Reach C a T ∧ 0 ≤ θ ∧ θ ≤ cap K τ (2*K) ∧ T.U = (b.lower f θ).region ∧
      S.occupied P ⊆ T.occupied P ∧ Work M f S T ∧
      ∀ i, (D i).Stored M T (tile i) ε N := by
  have ha : 0 ≤ a/2 := by linarith [(hb f.axis f.sign).1,(hb f.axis f.sign).2]
  have hS : Profile M f b 0 S :=
    ⟨hr,he.subset,fun x hx => he.symm ▸ hx.1,hb,le_rfl,ha,hf 0⟩
  obtain ⟨U,θ,hu,hθ,hg,hw,hh⟩ :=
    write_tiles D tile rank hL hd hq hi hsep hS (hf 1) Finset.univ (by simpa)
  have hc : Work M f S U := by
    refine hw.mono ?_
    rintro g v x ⟨i,_,hg,⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> exact ⟨hg,by decide⟩
  have hf' : Blank (M.port f 2) U := by
    intro x hx h'
    apply hf 2 x hx
    by_contra hn
    obtain ⟨i,_,_,⟨he,_⟩|⟨he,_⟩⟩ := hw _ _ _ hx h' hn <;> contradiction
  let p := M.port f 2
  let y := fun _ : Fin d => (0 : ℝ)
  let T := Slide.after p U b y θ
  have hy : Target f a y := fun _ _ => by simp [y,hu.pos]
  have hs := hu.slide hu.lo hu.hi hy
  have hgt : U.occupied P ⊆ T.occupied P := Slide.grow p
  have hcap : θ ≤ cap K τ (2*K) := by
    rw [Finset.card_univ] at hθ
    exact hθ.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) K] : (1:ℝ) ≤ 3*K+3) hn) hL.tau.le)
  refine ⟨T,θ,hs.reach p hu.reach,hu.lo,hcap,?_,hg.trans hgt,?_,?_⟩
  · rw [Bounds.lower_region _ _ hu.lo]
    exact hs.flatten p hu.room hf'
  · exact ChangedOnly.trans hc ((hs.changes (M := M) 2).mono fun _ _ _ h =>
      ⟨h.1,by rw [h.2.1]; decide⟩)
  · intro i
    refine (hh i (Finset.mem_univ _)).mono _ hgt ?_
    intro x hx ht
    by_contra ho
    have := (hs.changes (M := M) 2 _ _ _ hx.1 ht ho).2.1
    contradiction

end
end RieszBases.Cuts
