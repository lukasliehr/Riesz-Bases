module

public import RieszBases.Sufficiency.Cuts.Bank

@[expose] public section

/-!
# Effect of one translation at a writable site

The state is bounded between two profiles in a box. A shot of height
h keeps at least the profile with loss h. A translated test footprint
then covers every positive height up to h minus the old loss.
-/
open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {d : ℕ} {a η θ h : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S : State d} {f : Frame d} {b : Bounds d}
    {y : Fin d → ℝ} {p : Site C a f}

def InBox (b : Bounds d) (r a : ℝ) := ∀ i s, r ≤ b i s ∧ b i s ≤ a

def Target (f : Frame d) (a : ℝ) (y : Fin d → ℝ) :=
  ∀ i, i ≠ f.axis → |y i| ≤ a

structure Slide (S : State d) (b : Bounds d) (f : Frame d)
    (a h : ℝ) (y : Fin d → ℝ) : Prop where
  subset : S.U ⊆ b.region
  bound : InBox b 0 a
  height : 0 ≤ h ∧ h ≤ b.side f
  target : Target f a y

namespace Slide

variable (q : Slide S b f a h y) (p : Site C a f)

def after (p : Site C a f) (S : State d) (b : Bounds d) (y : Fin d → ℝ) (h : ℝ) :=
  S.shoot P (p.slide b y h)

include q

theorem small : 0 ≤ a := (q.bound f.axis f.sign).1.trans (q.bound _ _).2

theorem hit {x} (hx : x ∈ S.U) : p.atSite (x + p.slide b y h) := by
  intro i
  rw [← f.abs_tang]
  have h₁ := (b.mem_iff f x).mp (q.subset hx) i
  have h₂ := q.bound i (f.2 i)
  have h₃ := q.bound i (!f.2 i)
  by_cases hi : i = f.axis
  · subst i
    rw [Frame.tang,p.face,← Frame.height,p.slide_height]
    rw [abs_le]
    have h₄ : h ≤ b f.axis (f.2 f.axis) := q.height.2
    unfold Bounds.side Frame.sign
    constructor <;> linarith [q.height.1]
  · rw [p.slide_tang _ _ _ _ hi,abs_le]
    obtain ⟨hl,hu⟩ := abs_le.mp (q.target _ hi)
    constructor <;> linarith

theorem reach (hr : Reach C a S) : Reach C a (after p S b y h) :=
  hr.shoot _ f.axis f.sign fun _ hx => p.zone _ (q.hit p hx)

theorem keep {x} (hx : x ∈ S.U) (h₁ : f.proj x f.axis ≤ b.side f - h) :
    x ∈ (after p S b y h).U := by
  refine ⟨hx,Or.inl ((p.chart (q.hit p hx)).mpr ?_)⟩
  rw [p.slide_height]
  linarith

theorem room (hs : b.profile f θ ⊆ S.U) (hθ : θ ≤ h) :
    b.profile f h ⊆ (after p S b y h).U :=
  fun _ hx => q.keep p (hs ⟨hx.1,hx.2.trans (by linarith)⟩) hx.2

theorem unchanged {x} (hx : ¬p.atSite x) (hx' : ¬p.atSite (-x)) :
    x ∈ (after p S b y h).occupied P ↔ x ∈ S.occupied P := by
  have hh (z) (hz : ¬p.atSite z) (hu : z-p.slide b y h ∈ S.U) : False :=
    hz (by simpa using q.hit p hu)
  rw [after,State.shoot_mem]
  exact ⟨fun h => h.elim id fun h => (h.elim (hh _ hx) (hh _ hx')).elim,Or.inl⟩

theorem on_site {x} (hx : p.atSite x) :
    x ∈ (after p S b y h).occupied P ↔ x ∈ S.occupied P ∨ x-p.slide b y h ∈ S.U := by
  rw [after,State.shoot_mem]
  have hn : -x-p.slide b y h ∉ S.U :=
    fun hu => p.separate hx (by simpa using q.hit p hu)
  simp [hn]

theorem fresh {x} (hx : p.atSite x) (hx' : x ∈ (after p S b y h).occupied P)
    (ho : x ∉ S.occupied P) :
    x - p.slide b y h ∈ S.U ∧ f.height x ≤ h ∧
    ∀ i, i ≠ f.axis → f.tang p.center x i ≤ y i := by
  have h₁ := ((q.on_site p hx).mp hx').resolve_left ho
  obtain ⟨z,hz,rfl⟩ := mem_move.mpr h₁
  dsimp only
  rw [add_comm]
  refine ⟨by simpa using hz,?_,fun i hi => ?_⟩
  · rw [p.slide_height]
    unfold Bounds.side Frame.sign
    linarith [b.proj_le (q.subset hz) f f.axis]
  · rw [p.slide_tang _ _ _ _ hi]
    linarith [b.proj_le (q.subset hz) f i]

theorem covers (hb : InBox b (a/2) a) (hs : b.profile f θ ⊆ S.U)
    {x} (hx : p.atSite x) (hh : f.height x ≤ h - θ)
    (ht : ∀ i, i ≠ f.axis → f.tang p.center x i ∈ Icc (y i-a) (y i))
    (hθ : 0 ≤ θ) : x ∈ (after p S b y h).occupied P := by
  apply (q.on_site p hx).mpr
  by_cases h₀ : f.height x ≤ 0
  · exact Or.inl (Or.inl ((p.chart hx).mpr h₀))
  right
  apply hs
  let z := x - p.slide b y h
  have he : f.height x = f.proj z f.axis - b.side f + h := by
    simpa [z] using p.slide_height b y h z
  refine ⟨(b.mem_iff f z).mpr ?_,by change f.proj z _ ≤ _; linarith⟩
  intro i
  have h₁ := hb i (f.2 i)
  have h₂ := hb i (!f.2 i)
  by_cases hi : i = f.axis
  · subst i
    have hu := q.height.2
    unfold Bounds.side Frame.sign at he hu
    constructor <;> linarith [q.small]
  · have h₃ := p.slide_tang b y h z hi
    rw [show z + p.slide b y h = x from sub_add_cancel _ _] at h₃
    constructor <;> linarith [(ht _ hi).1,(ht _ hi).2]

end Slide
end RieszBases.Cuts
