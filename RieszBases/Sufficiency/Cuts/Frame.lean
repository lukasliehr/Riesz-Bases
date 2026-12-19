module

public import RieszBases.Sufficiency.Cuts.Trace

@[expose] public section

/-!
# Signed coordinates, boxes and writable sites
-/
open Set MeasureTheory Filter
open scoped Pointwise

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {d : ℕ} {a η : ℝ} {P : Set (Space d)} {B : Normal P} {C : Centers B η}

/-- Orientation of a group of coordinate tests. -/
abbrev Frame (d : ℕ) := Fin d × (Fin d → Bool)

namespace Frame
variable (f : Frame d)

def axis := f.1
def sign := f.2 f.axis
def proj (x : Space d) (i : Fin d) : ℝ := signed (f.2 i) (x i)
def height (x : Space d) := f.proj x f.axis - 1
def tang (p x : Space d) (i : Fin d) := f.proj x i - f.proj p i

theorem proj_add (x y : Space d) (i : Fin d) :
    f.proj (x+y) i = f.proj x i + f.proj y i := by
  simp [proj,signed_add]

theorem proj_sub (x y : Space d) (i : Fin d) :
    f.proj (x-y) i = f.proj x i - f.proj y i := by
  unfold proj signed
  split <;> simp; ring

theorem abs_proj (x : Space d) (i : Fin d) : |f.proj x i| = |x i| := by
  unfold proj signed
  split <;> simp

theorem opposite (x : Space d) (i : Fin d) :
    signed (!f.2 i) (x i) = - f.proj x i := by
  unfold proj
  cases f.2 i <;> simp [signed]

theorem abs_tang (p x : Space d) (i : Fin d) : |f.tang p x i| = |x i - p i| := by
  rw [tang,← proj_sub,abs_proj,PiLp.sub_apply]

theorem height_eq (x : Space d) :
    f.height x = signed f.sign x f.axis - 1 := by rw [signed_coord]; rfl

end Frame

abbrev Bounds (d : ℕ) := Fin d → Bool → ℝ

namespace Bounds

variable (b : Bounds d)

def region := {x : Space d | ∀ i s, signed s (x i) ≤ b i s}
def side (f : Frame d) := b f.axis f.sign
def profile (f : Frame d) (θ : ℝ) :=
  {x ∈ b.region | f.proj x f.axis ≤ b.side f - θ}

def lower (f : Frame d) (θ : ℝ) : Bounds d :=
  fun i s => if i = f.axis ∧ s = f.sign then b i s - θ else b i s

theorem proj_le {x : Space d} (hx : x ∈ b.region) (f : Frame d) (i : Fin d) :
    f.proj x i ≤ b i (f.2 i) := hx i _

theorem mem_iff (f : Frame d) (x : Space d) :
    x ∈ b.region ↔ ∀ i, -b i (!f.2 i) ≤ f.proj x i ∧ f.proj x i ≤ b i (f.2 i) := by
  constructor
  · intro hx i
    exact ⟨neg_le.mp (by rw [← f.opposite]; exact hx i _), hx i _⟩
  · intro h i s
    by_cases he : s = f.2 i
    · subst s; exact (h i).2
    · have he' : s = !f.2 i := by cases s <;> cases h' : f.2 i <;> simp [h'] at he ⊢
      rw [he',f.opposite,neg_le]
      exact (h i).1

theorem cube (d : ℕ) (a : ℝ) :
    Bounds.region (fun _ : Fin d => fun _ => a) = cube0 d a := by
  ext x
  simp [region,cube0,signed,abs_le,neg_le]

theorem lower_region (f : Frame d) {θ : ℝ} (hθ : 0 ≤ θ) :
    (b.lower f θ).region = b.profile f θ := by
  ext x
  constructor
  · intro h
    refine ⟨fun i s => ?_,?_⟩
    · have := h i s
      unfold lower at this
      split at this <;> linarith
    · have := h f.axis f.sign
      simpa [lower,side,Frame.sign,Frame.proj] using this
  · rintro ⟨h,h'⟩ i s
    unfold lower
    split
    · rename_i he
      obtain ⟨rfl,rfl⟩ := he
      exact h'
    · exact h i s

end Bounds

/-- All points of an accessible site are close enough for a chart,
and the reflected site is disjoint. -/
structure Site (C : Centers B η) (a : ℝ) (f : Frame d) where
  center : Space d
  face : f.proj center f.axis = 1
  zone : ∀ x, Near (5*a) x center → Zone C a f.axis f.sign x

namespace Site
variable {f : Frame d} (p : Site C a f)

def atSite (x : Space d) := Near (5*a) x p.center

theorem chart {x} (hx : p.atSite x) : x ∈ P ↔ f.height x ≤ 0 := by
  rw [(p.zone x hx).chart,Frame.height_eq,signed_coord,sub_nonpos]

theorem separate {x} (hx : p.atSite x) (h : p.atSite (-x)) : False :=
  (p.zone _ hx).separate (p.zone _ h)

def slide (b : Bounds d) (y : Fin d → ℝ) (h : ℝ) : Space d :=
  p.center + WithLp.toLp 2 (fun i => signed (f.2 i)
    ((if i = f.axis then h else y i) - b i (f.2 i)))

theorem slide_proj (b : Bounds d) (y : Fin d → ℝ) (h : ℝ) (i : Fin d) :
    f.proj (p.slide b y h) i = f.proj p.center i +
      ((if i = f.axis then h else y i) - b i (f.2 i)) := by
  rw [slide,Frame.proj_add]
  exact congrArg _ (signed_involutive _ _)

theorem slide_height (b : Bounds d) (y : Fin d → ℝ) (h : ℝ) (x : Space d) :
    f.height (x + p.slide b y h) = f.proj x f.axis - b.side f + h := by
  rw [Frame.height,Frame.proj_add,slide_proj,p.face,ite_eq_left rfl]
  unfold Bounds.side Frame.sign
  ring

theorem slide_tang (b : Bounds d) (y : Fin d → ℝ) (h : ℝ) (x : Space d)
    {i : Fin d} (hi : i ≠ f.axis) :
    f.tang p.center (x + p.slide b y h) i = f.proj x i - b i (f.2 i) + y i := by
  rw [Frame.tang,Frame.proj_add,slide_proj,ite_eq_right hi]
  ring

end Site
end RieszBases.Cuts
