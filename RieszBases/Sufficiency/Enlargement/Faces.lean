module

public import RieszBases.Sufficiency.Enlargement.Regions

@[expose] public section

/-!
# Signed sides and enlarged boxes
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations Cuts

variable {d : ℕ}

abbrev Side (d : ℕ) := Fin d × Bool

def height (e : Side d) (x : Space d) := signed e.2 (x e.1)

theorem height_add (e : Side d) (x y : Space d) : height e (x+y) = height e x + height e y := by
  rw [height, PiLp.add_apply, signed_add]
  rfl

theorem height_continuous (e : Side d) : Continuous (height e) := continuous_signed _ _

namespace Tile

variable (T : Tile d) {x : Space d}

def cap (e : Side d) := if e.2 then T.hi e.1 else -T.lo e.1

def swell (r : ℝ) : Set (Space d) :=
  box (fun i => T.lo i - r) (fun i => T.hi i + r)

theorem swell_step (r : ℝ) : BoxStep (T.swell r) := box_step _ _

theorem swell_compact (r : ℝ) : IsCompact (T.swell r) := box_compact _ _

theorem swell_iff (r : ℝ) : x ∈ T.swell r ↔ ∀ e : Side d, height e x ≤ T.cap e + r := by
  constructor
  · intro hx e
    rcases e with ⟨i,s⟩
    have hu : T.lo i - r ≤ x i ∧ x i ≤ T.hi i + r := hx i
    cases s <;> simp [height, signed, cap] <;> linarith
  · intro h i
    have hl := h (i,false)
    have hu := h (i,true)
    change T.lo i - r ≤ x i ∧ x i ≤ T.hi i + r
    simp [height, signed, cap] at hl hu
    exact ⟨by linarith,hu⟩

theorem carrier_iff : x ∈ T.carrier ↔ ∀ e : Side d, height e x ≤ T.cap e := by
  simpa [swell, carrier] using T.swell_iff (x := x) 0

theorem exists_max (e : Side d) : ∃ y ∈ T.carrier, height e y = T.cap e := by
  rcases e with ⟨i,s⟩
  cases s
  · exact ⟨WithLp.toLp 2 T.lo, fun j => ⟨le_rfl, (T.lt j).le⟩, rfl⟩
  · exact ⟨WithLp.toLp 2 T.hi, fun j => ⟨(T.lt j).le, le_rfl⟩, rfl⟩

theorem near_swell {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ T.swell r) : ∃ y ∈ T.carrier, Near r x y := by
  let y : Space d := WithLp.toLp 2 fun i => min (T.hi i) (max (T.lo i) (x i))
  refine ⟨y, ?_, ?_⟩
  · intro i
    exact ⟨le_min (T.lt i).le (le_max_left _ _), min_le_left _ _⟩
  intro i
  have hh : T.lo i - r ≤ x i ∧ x i ≤ T.hi i + r := hx i
  change |x i - min (T.hi i) (max (T.lo i) (x i))| ≤ r
  rw [abs_le]
  constructor
  · have := min_le_right (T.hi i) (max (T.lo i) (x i))
    have hm : max (T.lo i) (x i) ≤ x i+r := max_le (by linarith) (by linarith)
    linarith
  · have hm : x i - r ≤ min (T.hi i) (max (T.lo i) (x i)) :=
      le_min (by linarith) (le_trans (by linarith : x i - r ≤ x i) (le_max_right _ _))
    linarith


theorem shifted_swell {U : Tile d} {v : Space d}
    (h : move v U.carrier ⊆ T.carrier) {r : ℝ} (hx : x ∈ U.swell r) (e : Side d) :
    height e (v+x) ≤ T.cap e + r := by
  obtain ⟨y,hy,he⟩ := U.exists_max e
  have hh := T.carrier_iff.mp (h ⟨y,hy,rfl⟩) e
  rw [height_add,he] at hh
  rw [height_add]
  linarith [U.swell_iff _ |>.mp hx e]

theorem eventually_swell {P S : Set (Space d)} (hp : IsCompact P) (hs : IsOpen S)
    (h : P ∩ T.carrier ⊆ S) :
    ∀ᶠ r in 𝓝 (0:ℝ), P ∩ T.swell r ⊆ S := by
  have he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ P, x ∈ T.swell r → x ∈ S := by
    refine hp.eventually_forall_of_forall_eventually ?_
    intro x hx
    by_cases hc : x ∈ T.carrier
    · have h₀ : ∀ᶠ y : ℝ × Space d in 𝓝 (0,x), y.2 ∈ S :=
        (continuous_snd.tendsto _).eventually (hs.mem_nhds (h ⟨hx,hc⟩))
      exact h₀.mono fun _ hy _ => hy
    rw [carrier_iff, not_forall] at hc
    obtain ⟨e,he⟩ := hc
    have hu : ∀ᶠ y : ℝ × Space d in 𝓝 (0,x), T.cap e + y.1 < height e y.2 :=
      (continuous_const.add continuous_fst).continuousAt.eventually_lt
        ((height_continuous e).comp continuous_snd).continuousAt
        (by simpa using not_le.mp he)
    exact hu.mono fun y hy hy' => (hy.not_ge ((T.swell_iff _).mp hy' e)).elim
  exact he.mono fun _ h _ hx => h _ hx.1 hx.2

end Tile

end RieszBases.Construction.Subdivision
