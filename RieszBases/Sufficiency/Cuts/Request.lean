module

public import RieszBases.Sufficiency.Cuts.Write

@[expose] public section

/-!
# Lattice placement of the test windows

Each request tests an inequality at one height. A raised cut will
later be represented by two requests, one with the prescribed
quadrants and another imposing the flat cap.
-/
open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d K : ℕ} {a η θ h ε τ δ : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S T : State d} {f : Frame d} {b : Bounds d}
    {M : Bank C a} {q : Tile f a}

structure Request (d : ℕ) where
  W : Set (Space d)
  β : ℝ
  Y : Finset (Space d)
  R : ℝ

namespace Request

variable (D : Request d)

def raised (f : Frame d) (x : Space d) :=
  ∃ z ∈ D.Y, ∀ i, i ≠ f.axis → f.proj x i ≤ z i

structure Small (f : Frame d) (ε δ : ℝ) (K : ℕ) : Prop where
  radius : δ ≤ D.R
  near : ∃ p, ∀ z ∈ D.W, Near D.R z p
  height : ∀ z ∈ D.W, |f.proj z f.axis - D.β| ≤ 2*D.R + ε
  size : D.Y.card ≤ K

def reads (f : Frame d) (ε : ℝ) (O : Set (Space d)) (N : ℕ) (l : Index d) :=
  ∀ z ∈ D.W,
    (z + scaled N l ∈ O → f.proj z f.axis ≤ D.β ∨ D.raised f z) ∧
    (f.proj z f.axis ≤ D.β → z + scaled N l ∈ O) ∧
    (D.raised f z → f.proj z f.axis ≤ D.β + ε → z + scaled N l ∈ O)

def Stored (M : Bank C a) (S : State d) (q : Tile f a) (ε : ℝ) (N : ℕ) :=
  ∃ l : Index d, (∀ z ∈ D.W, q.inside (M.port f 0) (z + scaled N l)) ∧
    D.reads f ε (S.occupied P) N l

theorem Stored.mono (h : D.Stored M S q ε N) (hg : S.occupied P ⊆ T.occupied P)
    (hu : ∀ x, q.inside (M.port f 0) x → x ∈ T.occupied P → x ∈ S.occupied P) :
    D.Stored M T q ε N := by
  obtain ⟨l,hl,hr⟩ := h
  refine ⟨l,hl,fun z hz => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hr _ hz
  exact ⟨fun h => h₁ (hu _ (hl _ hz) h),fun h => hg (h₂ h),fun h h' => hg (h₃ h h')⟩

private theorem round_up (hN : 0 < N) (x : ℝ) :
    ∃ k : ℤ, x < (N : ℝ)⁻¹ * k ∧ (N : ℝ)⁻¹ * k ≤ x + 1 / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨⌊N * x⌋ + 1,?_⟩
  rw [← div_eq_inv_mul,lt_div_iff₀' hn,div_le_iff₀' hn,mul_add,mul_div_cancel₀ _ hn.ne']
  push_cast
  exact ⟨Int.lt_floor_add_one _,add_le_add_left (Int.floor_le _) _⟩

theorem place (hN : 0 < N) (hδ : 0 < δ) (hg : 1 / (N : ℝ) ≤ δ) (hε : ε ≤ δ)
    (hd : D.Small f ε δ K) (hq : 8 * D.R ≤ q.side) (p : Site C a f)
    (hθ : 0 ≤ θ) (ht : θ ≤ a/2) :
    ∃ (l : Index d) (h : ℝ), θ < h ∧ h ≤ θ + 1/N ∧
      ∀ z ∈ D.W, q.inside p (z + scaled N l) ∧
        f.height (z + scaled N l) = f.proj z f.axis - D.β + h := by
  obtain ⟨x,hx⟩ := hd.near
  let w := fun i => f.proj p.center i - f.proj x i + q.corner i - q.side/2
  let target := fun i => if i = f.axis then 1 + θ - D.β else w i
  choose k hk hk' using fun i => round_up hN (target i)
  let l : Index d := fun i => signed (f.2 i) (k i)
  have he (i) : f.proj (scaled N l) i = (N : ℝ)⁻¹ * k i := by
    unfold Frame.proj
    simp only [scaled,intVec,PiLp.smul_apply,smul_eq_mul,l]
    cases f.2 i <;> simp [signed]
  have hu (i) : target i < f.proj (scaled N l) i ∧ f.proj (scaled N l) i ≤ target i + 1/N :=
    by rw [he]; exact ⟨hk i,hk' i⟩
  let h := f.proj (scaled N l) f.axis - 1 + D.β
  have h₀ := hu f.axis
  simp only [target,ite_true] at h₀
  have h₁ : θ < h := by unfold h; linarith
  have h₂ : h ≤ θ + 1/N := by unfold h; linarith
  refine ⟨l,h,h₁,h₂,fun z hz => ?_⟩
  have hh : f.height (z + scaled N l) = f.proj z f.axis - D.β + h := by
    rw [Frame.height,Frame.proj_add]
    unfold h; ring
  have htan (i) (hi : i ≠ f.axis) :
      f.tang p.center (z + scaled N l) i ∈ Ioo (q.corner i - q.side) (q.corner i) := by
    have hu' := hu i
    simp only [target,ite_eq_right hi,w] at hu'
    have hne := hx z hz i
    rw [← f.abs_tang] at hne
    obtain ⟨h₃,h₄⟩ := abs_le.mp hne
    unfold Frame.tang at h₃ h₄ ⊢
    rw [Frame.proj_add]
    constructor <;> linarith [hd.radius]
  refine ⟨⟨?_,htan⟩,hh⟩
  intro i
  rw [← f.abs_tang,abs_le]
  by_cases hi : i = f.axis
  · subst i
    rw [Frame.tang,p.face,← Frame.height,hh]
    have he := abs_le.mp (hd.height _ hz)
    constructor <;> linarith [hd.radius,q.small]
  · have hh := htan i hi
    constructor <;> linarith [hh.1,hh.2,(q.interval i hi).1,(q.interval i hi).2,q.positive,q.small]

def quadrants (f : Frame d) (p : Site C a f) (N : ℕ) (l : Index d) :=
  D.Y.image (fun z i => z i + f.proj (scaled N l) i - f.proj p.center i)

theorem lit_iff (p : Site C a f) (l : Index d) (x : Space d) :
    lit f p (D.quadrants f p N l) (x + scaled N l) ↔ D.raised f x := by
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨z,hz,fun i hi => ?_⟩
    have := h i hi
    simp only [Frame.tang,Frame.proj_add] at this
    linarith
  · rintro ⟨z,hz,h⟩
    refine ⟨_,Finset.mem_image_of_mem _ hz,fun i hi => ?_⟩
    simp only [Frame.tang,Frame.proj_add]
    linarith [h i hi]

end Request
end RieszBases.Cuts
