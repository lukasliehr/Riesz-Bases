module

public import RieszBases.Sufficiency.Cuts.Tile

@[expose] public section

/-!
# Programming a height profile over a single tile
-/
open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {d : ℕ} {a η θ h ε : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S T U : State d} {f g : Frame d} {b : Bounds d}
    {y : Fin d → ℝ} {p : Site C a f} {M : Bank C a} {q : Tile f a}

def Clear (M : Bank C a) (S : State d) (q : Tile f a) :=
  ∀ x, q.mirror.inside (M.port f 1) x → x ∈ S.occupied P → f.height x ≤ 0

def footprint (M : Bank C a) (q : Tile f a) (g : Frame d) (v : Role) (x : Space d) :=
  g = f ∧ ((v = 0 ∧ ∀ i, i ≠ f.axis → f.tang (M.port f 0).center x i ≤ q.corner i) ∨
    (v = 1 ∧ ∀ i, i ≠ f.axis → f.tang (M.port f 1).center x i ≤ q.mirror.corner i))

theorem footprint_old (hc : ChangedOnly M S T (footprint M q))
    {r : Tile f a} (h : r.separated q) {x : Space d}
    (hx : r.inside (M.port f 0) x) (ht : x ∈ T.occupied P) : x ∈ S.occupied P := by
  by_contra hn
  obtain ⟨_,⟨_,h'⟩|⟨h',_⟩⟩ := hc _ _ _ hx.1 ht hn
  · exact r.excludes q h hx h'
  · contradiction

theorem footprint_clear (hc : ChangedOnly M S T (footprint M q))
    {r : Tile f a} (h : q.separated r) (hr : Clear M S r) : Clear M T r := by
  intro x hx ht
  apply hr x hx
  by_contra hn
  obtain ⟨_,⟨h',_⟩|⟨_,h'⟩⟩ := hc _ _ _ hx.1 ht hn
  · contradiction
  · exact r.mirror.excludes q.mirror (q.flip r h) hx h'

theorem baseline (hS : Profile M f b θ S) (hclear : Clear M S q)
    (hh : θ < h) (hh' : θ+h ≤ a/2) :
    ∃ T, Profile M f b (θ+h) T ∧ S.occupied P ⊆ T.occupied P ∧
      ChangedOnly M S T (footprint M q) ∧
      ∀ x, q.inside (M.port f 0) x → (x ∈ T.occupied P ↔ f.height x ≤ h) := by
  let p := M.port f 0
  let r := M.port f 1
  let U := Slide.after r S b q.mirror.corner θ
  let T := Slide.after p U b q.corner (θ+h)
  have hu : Profile M f b θ U := hS.advance le_rfl hS.hi q.mirror.target 1
  have ht : Profile M f b (θ+h) T :=
    hu.advance (by linarith [hS.lo]) hh' q.target 0
  have h₁ := hS.slide hS.lo hS.hi q.mirror.target
  have h₂ := hu.slide (hS.lo.trans (by linarith [hS.lo])) hh' q.target
  have hch₁ : ChangedOnly M S U (footprint M q) :=
    (h₁.changes (M := M) 1).mono (fun _ _ _ h => ⟨h.1,.inr h.2⟩)
  have hch₂ : ChangedOnly M U T (footprint M q) :=
    (h₂.changes (M := M) 0).mono (fun _ _ _ h => ⟨h.1,.inl h.2⟩)
  refine ⟨T,ht,(Slide.grow r).trans (Slide.grow p),hch₁.trans hch₂,?_⟩
  intro x hx
  constructor
  · intro hm
    by_cases h₀ : x ∈ U.occupied P
    · exact (hu.top x hx.1 h₀).trans hh.le
    let z := x - p.slide b q.corner (θ+h)
    have hz : z ∈ U.U := (h₂.fresh p hx.1 hm h₀).1
    have hz' : z + p.slide b q.corner (θ+h) = x := sub_add_cancel _ _
    have hxr : q.mirror.inside r (z + r.slide b q.mirror.corner θ) := by
      refine ⟨h₁.hit r hz.1,fun i hi => ?_⟩
      have ht := hx.2 i hi
      rw [← hz',p.slide_tang _ _ _ _ hi] at ht
      rw [r.slide_tang _ _ _ _ hi]
      simp only [Tile.mirror,Set.mem_Ioo] at *
      constructor <;> linarith
    have hh₀ := hclear _ hxr hz.2
    rw [r.slide_height] at hh₀
    rw [← hz',p.slide_height]
    linarith
  · intro hm
    exact h₂.covers p hu.bound hu.room hx.1 (by linarith) (q.strip hx) hu.lo


def lit (f : Frame d) (p : Site C a f) (Y : Finset (Fin d → ℝ)) (x : Space d) :=
  ∃ y ∈ Y, ∀ i, i ≠ f.axis → f.tang p.center x i ≤ y i

def display (M : Bank C a) (S : State d) (q : Tile f a)
    (h ε : ℝ) (Y : Finset (Fin d → ℝ)) :=
  ∀ x, q.inside (M.port f 0) x →
    (x ∈ S.occupied P → f.height x ≤ h ∨ lit f (M.port f 0) Y x) ∧
    (f.height x ≤ h → x ∈ S.occupied P) ∧
    (lit f (M.port f 0) Y x → f.height x ≤ h + ε → x ∈ S.occupied P)

def clip (q : Tile f a) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i => min (q.corner i) (max (q.corner i - q.side) (y i))

theorem clip_bounds (q : Tile f a) (y : Fin d → ℝ) (i : Fin d) :
    q.corner i - q.side ≤ clip q y i ∧ clip q y i ≤ q.corner i :=
  ⟨le_min (sub_le_self _ q.positive.le) (le_max_left _ _),min_le_left _ _⟩

theorem clip_target (q : Tile f a) (y : Fin d → ℝ) : Target f a (clip q y) := by
  intro i hi
  rw [abs_le]
  have h := q.interval i hi
  have hc := clip_bounds q y i
  constructor <;> linarith [q.small,q.positive]

open scoped Classical in
theorem quadrant_step {Y : Finset (Fin d → ℝ)} (hS : Profile M f b θ S)
    (h₁ : 0 ≤ h + ε) (h₂ : θ + (h + ε) ≤ a/2)
    (hd : display M S q h ε Y) (y : Fin d → ℝ) :
    ∃ T, Profile M f b (θ + (h+ε)) T ∧ S.occupied P ⊆ T.occupied P ∧
      ChangedOnly M S T (footprint M q) ∧ display M T q h ε (insert y Y) := by
  let p := M.port f 0
  let T := Slide.after p S b (clip q y) (θ + (h+ε))
  have hs := hS.slide (add_nonneg hS.lo h₁) h₂ (clip_target q y)
  have hsub : S.occupied P ⊆ T.occupied P := Slide.grow p
  refine ⟨T,hS.advance (le_add_of_nonneg_right h₁) h₂ (clip_target q y) 0,hsub,?_,?_⟩
  · exact (hs.changes (M := M) 0).mono (fun _ _ _ h => ⟨h.1,.inl
      ⟨h.2.1,fun i hi => (h.2.2 i hi).trans (clip_bounds _ _ _).2⟩⟩)
  · intro x hx
    obtain ⟨hleft,hright,hraise⟩ := hd x hx
    refine ⟨fun h => ?_,fun h => hsub (hright h),?_⟩
    · by_cases hm : x ∈ S.occupied P
      · rcases hleft hm with hl | ⟨w,hw,he⟩
        · exact .inl hl
        · exact .inr ⟨w,Finset.mem_insert_of_mem hw,he⟩
      · have he := (hs.fresh p hx.1 h hm).2.2
        refine .inr ⟨y,Finset.mem_insert_self _ _,fun i hi => ?_⟩
        have hle := (he i hi).trans (min_le_right _ _)
        exact (le_max_iff.mp hle).resolve_left (hx.2 i hi).1.not_ge
    · rintro ⟨w,hw,he⟩ hh
      rcases Finset.mem_insert.mp hw with rfl | hw
      · apply hs.covers p hS.bound hS.room hx.1 (by linarith) _ hS.lo
        intro i hi
        exact ⟨(sub_le_sub_right (clip_bounds q _ i).2 a).trans (q.strip hx i hi).1,
          le_min (hx.2 i hi).2.le ((he i hi).trans (le_max_right _ _))⟩
      · exact hsub (hraise ⟨w,hw,he⟩ hh)


theorem program (hS : Profile M f b θ S) (hclear : Clear M S q)
    (hh : θ < h) (he : 0 ≤ ε) (Y : Finset (Fin d → ℝ))
    (hmax : θ + h + Y.card * (h + ε) ≤ a/2) :
    ∃ T, Profile M f b (θ + h + Y.card * (h+ε)) T ∧ S.occupied P ⊆ T.occupied P ∧
      ChangedOnly M S T (footprint M q) ∧ display M T q h ε Y := by
  classical
  have hp : 0 ≤ h + ε := by linarith [hS.lo]
  induction Y using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,add_zero] at hmax ⊢
    obtain ⟨T,ht,hu,hc,he⟩ := baseline hS hclear hh hmax
    exact ⟨T,ht,hu,hc,fun x hx =>
      ⟨fun h => Or.inl ((he _ hx).mp h),(he _ hx).mpr,by simp [lit]⟩⟩
  | @insert y Y hy ih =>
    rw [Finset.card_insert_of_notMem hy,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      ← add_assoc] at hmax ⊢
    obtain ⟨U,hu,h₁,h₂,h₃⟩ := ih (by linarith)
    obtain ⟨T,ht,g₁,g₂,g₃⟩ := quadrant_step hu hp hmax h₃ y
    exact ⟨T,ht,h₁.trans g₁,h₂.trans g₂,g₃⟩

end RieszBases.Cuts
