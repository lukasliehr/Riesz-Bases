module

public import RieszBases.Sufficiency.Cuts.Slides

@[expose] public section

/-!
# Footprints, reflected tiles, and changes of occupation
-/
open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {d : ℕ} {a η θ h : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S T U : State d} {f g : Frame d} {b : Bounds d}
    {y : Fin d → ℝ} {p : Site C a f} {M : Bank C a} {u v : Role}

structure Tile (f : Frame d) (a : ℝ) where
  side : ℝ
  corner : Fin d → ℝ
  positive : 0 < side
  small : side ≤ a
  interval : ∀ i, i ≠ f.axis → side ≤ corner i ∧ corner i ≤ a

namespace Tile

variable (q r : Tile f a)

def mirror : Tile f a where
  side := q.side
  corner i := a + q.side - q.corner i
  positive := q.positive
  small := q.small
  interval := by
    intro i hi
    constructor <;> linarith [(q.interval i hi).1,(q.interval i hi).2]

theorem target : Target f a q.corner := by
  intro i hi
  rw [abs_le]
  constructor <;> linarith [q.positive,q.small,(q.interval i hi).1,(q.interval i hi).2]

def inside (p : Site C a f) (x : Space d) :=
  p.atSite x ∧ ∀ i, i ≠ f.axis →
    f.tang p.center x i ∈ Ioo (q.corner i - q.side) (q.corner i)

def separated := ∃ i, i ≠ f.axis ∧ r.corner i ≤ q.corner i - q.side

theorem flip (h : q.separated r) : r.mirror.separated q.mirror := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨i,hi,by simp only [mirror]; linarith⟩

theorem excludes {x : Space d} (h : q.separated r) (hx : q.inside p x)
    (hy : ∀ i, i ≠ f.axis → f.tang p.center x i ≤ r.corner i) : False := by
  obtain ⟨i,hi,hh⟩ := h
  exact (hx.2 i hi).1.not_ge ((hy i hi).trans hh)

theorem disjoint {x : Space d} (h : q.separated r) (hx : q.inside p x) (hx' : r.inside p x) : False :=
  q.excludes r h hx (fun i hi => (hx'.2 i hi).2.le)

theorem strip {x : Space d} (hx : q.inside p x) (i : Fin d) (hi : i ≠ f.axis) :
    f.tang p.center x i ∈ Icc (q.corner i-a) (q.corner i) :=
  ⟨by linarith [(hx.2 i hi).1,q.small],(hx.2 i hi).2.le⟩

end Tile

def ChangedOnly (M : Bank C a) (S T : State d)
    (W : Frame d → Role → Space d → Prop) : Prop :=
  ∀ g v x, (M.port g v).atSite x → x ∈ T.occupied P → x ∉ S.occupied P → W g v x

namespace ChangedOnly

variable {V W : Frame d → Role → Space d → Prop}

theorem mono (h : ChangedOnly M S T V) (hle : ∀ g v x, V g v x → W g v x) :
    ChangedOnly M S T W := fun g v x hx hy hz => hle g v x (h g v x hx hy hz)

theorem trans (h : ChangedOnly M S T W) (h' : ChangedOnly M T U W) :
    ChangedOnly M S U W := by
  intro g v x hx hu hs
  by_cases ht : x ∈ T.occupied P
  · exact h g v x hx ht hs
  · exact h' g v x hx hu ht

end ChangedOnly

namespace Slide

variable (hs : Slide S b f a h y) (p : Site C a f)

theorem grow : S.occupied P ⊆ (after p S b y h).occupied P :=
  fun _ hx => (State.shoot_mem _ _ _).mpr (Or.inl hx)

include hs in
theorem changes (u : Role) :
    ChangedOnly M S (after (M.port f u) S b y h)
      (fun g v x => g = f ∧ v = u ∧ ∀ i, i ≠ f.axis →
        f.tang (M.port f u).center x i ≤ y i) := by
  intro g v x hx hnew hold
  obtain h₁ | h₂ := ((State.shoot_mem _ _ _).mp hnew).resolve_left hold
  · have hh : (M.port f u).atSite x := by simpa using hs.hit (M.port f u) h₁
    obtain ⟨rfl,rfl,_⟩ := M.unique (s := true) (t := true) (z := x) hx hh
    exact ⟨rfl,rfl,(hs.fresh _ hx hnew hold).2.2⟩
  · have hh : (M.port f u).atSite (-x) := by simpa using hs.hit (M.port f u) h₂
    exact (by decide : true ≠ false) (M.unique (s := true) (t := false) (z := x) hx hh).2.2 |>.elim

include hs in
theorem flatten (hU : b.profile f h ⊆ S.U)
    (hc : ∀ x, p.atSite x → x ∈ S.occupied P → f.height x ≤ 0) :
    (after p S b y h).U = b.profile f h := by
  apply Set.Subset.antisymm _ (hs.room p hU le_rfl)
  intro x hx
  have hh := hc _ (hs.hit p hx.1) hx.2
  rw [p.slide_height] at hh
  exact ⟨hs.subset hx.1,by linarith⟩

end Slide

structure Profile (M : Bank C a) (f : Frame d) (b : Bounds d) (θ : ℝ) (S : State d) : Prop where
  reach : Reach C a S
  subset : S.U ⊆ b.region
  room : b.profile f θ ⊆ S.U
  bound : InBox b (a/2) a
  lo : 0 ≤ θ
  hi : θ ≤ a/2
  top : ∀ x, (M.port f 0).atSite x → x ∈ S.occupied P → f.height x ≤ θ

namespace Profile
variable (hS : Profile M f b θ S)

include hS

theorem pos : 0 ≤ a := by linarith [hS.lo,hS.hi]

theorem slide (h₁ : 0 ≤ h) (h₂ : h ≤ a/2) (hy : Target f a y) :
    Slide S b f a h y :=
  ⟨hS.subset,fun i s => ⟨by linarith [hS.pos,(hS.bound i s).1],(hS.bound i s).2⟩,
    ⟨h₁,h₂.trans (hS.bound _ _).1⟩,hy⟩

theorem advance (h₁ : θ ≤ h) (h₂ : h ≤ a/2) (hy : Target f a y) (u : Role) :
    Profile M f b h (Slide.after (M.port f u) S b y h) := by
  have q := hS.slide (hS.lo.trans h₁) h₂ hy
  refine ⟨q.reach _ hS.reach,fun _ hx => hS.subset hx.1,q.room _ hS.room h₁,hS.bound,
    hS.lo.trans h₁,h₂,?_⟩
  intro x hx hx'
  by_cases h : x ∈ S.occupied P
  · exact (hS.top x hx h).trans h₁
  obtain ⟨_,rfl,_⟩ := q.changes (M := M) u _ _ _ hx hx' h
  exact (q.fresh _ hx hx' h).2.1

end Profile
end RieszBases.Cuts
