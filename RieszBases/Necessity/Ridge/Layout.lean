module

public import RieszBases.Necessity.Ridge.Middle

@[expose] public section

/-!
# The two extreme height sections

At a fixed height the transverse coordinate ranges from l to l+w.
The relevant endpoint convention removes the right endpoint for a positive
transverse displacement, and the left endpoint for a negative one.
-/

open Filter Topology Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def atHeight (h : ℝ) : Set (E^(n+2)) := {x | x 0 = h}

def atTransverse (r : ℝ) : Set (E^(n+2)) := {x | horizontal x = r}

def planePt (h r : ℝ) : E^2 := WithLp.toLp 2 ![h,r]

@[simp] theorem planePt_zero : planePt 0 0 = 0 := by ext i; fin_cases i <;> rfl

theorem planePt_add (a r b t : ℝ) :
    planePt a r + planePt b t = planePt (a+b) (r+t) := by
  ext i; fin_cases i <;> rfl

theorem lead_eq (x : E^(n+2)) (h r : ℝ) :
    lead x = planePt h r ↔ x 0 = h ∧ horizontal x = r := by
  constructor
  · intro he
    exact ⟨congrArg (fun z : E^2 => z 0) he,congrArg (fun z : E^2 => z 1) he⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem measurable_height (h : ℝ) : MeasurableSet (atHeight (n := n) h) :=
  measurableSet_eq_fun continuous_coord0.measurable measurable_const

theorem measurable_transverse (r : ℝ) : MeasurableSet (atTransverse (n := n) r) :=
  measurableSet_eq_fun (PiLp.continuous_apply 2 _ (Fin.succ 0)).measurable measurable_const

namespace Poly

def row (P : Poly n) (h : ℝ) := P.K ∩ atHeight h

def fiber (P : Poly n) (h r : ℝ) : Set (E^n) := {y | consE h (consE r y) ∈ P.K}

def edge (P : Poly n) (h r : ℝ) := P.row h \ atTransverse r

theorem measurable_row (P : Poly n) (h : ℝ) : MeasurableSet (P.row h) :=
  P.measurable.inter (measurable_height h)

theorem measurable_fiber (P : Poly n) (h r : ℝ) : MeasurableSet (P.fiber h r) :=
  (measurable_consE.comp (measurable_const.prodMk
    (measurable_consE.comp (measurable_const.prodMk measurable_id)))) P.measurable

theorem measurable_edge (P : Poly n) (h r : ℝ) : MeasurableSet (P.edge h r) :=
  (P.measurable_row h).diff (measurable_transverse r)

theorem fiber_small (P : Poly n) (h r : ℝ) : P.fiber h r ⊆ cCube n := by
  intro y hy i
  have he : |y i| < 1 / 4 := P.small (consE h (consE r y)) hy i.succ.succ
  rw [abs_lt] at he
  exact ⟨by linarith, by linarith⟩

theorem endpoint_set (P : Poly n) (h r : ℝ) :
    pointSet n (planePt h r) ∩ tailSet (P.fiber h r) = P.row h ∩ atTransverse r := by
  ext x
  change (lead x = planePt h r ∧ consE h (consE r (tails x)) ∈ P.K) ↔
    (x ∈ P.K ∧ x 0 = h) ∧ horizontal x = r
  rw [lead_eq]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,hx⟩
    rw [split] at hx
    exact ⟨⟨hx,rfl⟩,rfl⟩
  · rintro ⟨⟨hx,rfl⟩,rfl⟩
    rw [split]
    exact ⟨⟨rfl,rfl⟩,hx⟩

end Poly

/-- Transverse extrema and their witnesses on one face. -/
structure SpanAt (P : Poly n) (h l r : ℝ) : Prop where
  left : ∃ x ∈ P.row h, horizontal x = l
  right : ∃ x ∈ P.row h, horizontal x = r
  bounds : ∀ x ∈ P.row h, l ≤ horizontal x ∧ horizontal x ≤ r

/-- In coordinates based at the lower left endpoint. -/
structure Layout (P : Poly n) where
  H : ℝ
  L : ℝ
  c : ℝ
  hH : 0 < H
  hL : 0 < L
  heights : ∀ x ∈ P.K, 0 ≤ x 0 ∧ x 0 ≤ H
  lower : SpanAt P 0 0 L
  upper : SpanAt P H c (c+L)

variable {P : Poly n} {h l r : ℝ}

theorem SpanAt.canMove (p : SpanAt P h l r) (σ : Bool) {x : E^(n+2)}
    (hr : P.Regular x) (hx : x ∈ P.row h) :
    P.CanMove σ x ↔ horizontal x ≠ if σ then r else l := by
  obtain ⟨hl,hu⟩ := p.bounds x hx
  constructor
  · intro hm
    obtain ⟨y,hy,hh,ht⟩ := P.transverse_move hr hx.1 hm
    have hb := p.bounds y ⟨hy,hh.trans hx.2⟩
    cases σ <;> simp only [sign_true,sign_false,one_mul,neg_mul,ite_true,Bool.false_eq_true,
      ite_false] at ht ⊢ <;> intro he <;> linarith
  · intro hne
    cases σ
    · obtain ⟨y,hy,he⟩ := p.left
      refine P.canMove_of_mem hy.1 (hy.2.trans hx.2.symm) ?_
      change horizontal x ≠ l at hne
      rw [sign_false,he]; linarith [lt_of_le_of_ne hl (Ne.symm hne)]
    · obtain ⟨y,hy,he⟩ := p.right
      refine P.canMove_of_mem hy.1 (hy.2.trans hx.2.symm) ?_
      change horizontal x ≠ r at hne
      rw [sign_true,he]; linarith [lt_of_le_of_ne hu hne]

namespace Layout

variable (p : Layout P)

theorem mem_pos (σ : Bool) {x : E^(n+2)} (hr : P.Regular x) :
    x ∈ P.limit σ true ↔ x ∈ P.middle p.H σ ∪ P.edge 0 (if σ then p.L else 0) := by
  constructor
  · intro hx
    have hk := ((P.limit_mem _ _ _).mp hx).1
    have hm := P.limit_move hx
    obtain ⟨y,hy,hh⟩ := P.limit_height hx
    rw [sign_true,one_mul] at hh
    rcases (p.heights x hk).1.eq_or_lt with h | h
    · have hrow : x ∈ P.row 0 := ⟨hk,h.symm⟩
      exact Or.inr ⟨hrow,(p.lower.canMove σ hr hrow).mp hm⟩
    exact Or.inl ⟨hk,⟨h,by linarith [(p.heights _ hy).2]⟩,hm⟩
  · intro hx
    obtain ⟨y,hy,_⟩ := p.upper.left
    have hhy : y 0 = p.H := hy.2
    rcases hx with hx | hx
    · exact P.mem_limit_of_move hr hx.1 hx.2.2 hy.1 (by
        rw [sign_true,one_mul]; linarith [hx.2.1.2])
    · have hhx : x 0 = 0 := hx.1.2
      exact P.mem_limit_of_move hr hx.1.1 ((p.lower.canMove σ hr hx.1).mpr hx.2) hy.1
        (by rw [sign_true,one_mul];linarith [p.hH])

theorem mem_neg (σ : Bool) {x : E^(n+2)} (hr : P.Regular x) :
    x ∈ P.limit σ false ↔ x ∈ P.middle p.H σ ∪ P.edge p.H (if σ then p.c+p.L else p.c) := by
  constructor
  · intro hx
    have hk := ((P.limit_mem _ _ _).mp hx).1
    have hm := P.limit_move hx
    obtain ⟨y,hy,hh⟩ := P.limit_height hx
    rw [sign_false,neg_mul,one_mul] at hh
    rcases (p.heights x hk).2.eq_or_lt with h | h
    · have hrow : x ∈ P.row p.H := ⟨hk,h⟩
      exact Or.inr ⟨hrow,(p.upper.canMove σ hr hrow).mp hm⟩
    exact Or.inl ⟨hk,⟨by linarith [(p.heights _ hy).1],h⟩,hm⟩
  · intro hx
    obtain ⟨y,hy,_⟩ := p.lower.left
    have hhy : y 0 = 0 := hy.2
    rcases hx with hx | hx
    · exact P.mem_limit_of_move hr hx.1 hx.2.2 hy.1 (by
        rw [sign_false,neg_mul,one_mul]; linarith [hx.2.1.1])
    · have hhx : x 0 = p.H := hx.1.2
      exact P.mem_limit_of_move hr hx.1.1 ((p.upper.canMove σ hr hx.1).mpr hx.2) hy.1
        (by rw [sign_false,neg_mul,one_mul];linarith [p.hH])

end Layout

end RieszBases.Ridge
