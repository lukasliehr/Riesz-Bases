module

public import RieszBases.Sufficiency.Cuts.Request

@[expose] public section

/-!
# Uniform parameter bounds for programming
-/
open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d K n : ℕ} {a η θ h ε τ δ : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S T : State d} {f : Frame d} {b : Bounds d}
    {M : Bank C a} {q : Tile f a}

def cap (K : ℕ) (τ : ℝ) (n : ℕ) := (3 * K + 3 : ℝ) ^ n * τ

structure Limits (a δ τ ε : ℝ) (K N : ℕ) : Prop where
  pos : 0 < N
  tau : 0 < τ
  mesh : 1 / (N : ℝ) ≤ τ
  radius : τ ≤ δ
  width : 0 ≤ ε ∧ ε ≤ τ
  small : cap K τ (2*K) ≤ a/2

namespace Limits

variable (hL : Limits a δ τ ε K N)
include hL

theorem tau_le (n : ℕ) : τ ≤ cap K τ n := by
  exact le_mul_of_one_le_left hL.tau.le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) K]))

theorem bound (hn : n ≤ 2*K) : cap K τ n ≤ a/2 :=
  le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) K] : (1:ℝ) ≤ 3*K+3) hn) hL.tau.le)
    hL.small

theorem step (hθ : θ ≤ cap K τ n) (hh : h ≤ θ + 1/N)
    {k : ℕ} (hk : k ≤ K) : θ + h + k * (h+ε) ≤ cap K τ (n+1) := by
  have ht := hL.tau_le n
  have hp := hL.tau
  have h₁ : h + ε ≤ 3 * cap K τ n := by linarith [hL.mesh,hL.width.2]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) k)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k : ℝ) ≤ K)
    (show 0 ≤ 3 * cap K τ n by linarith)
  rw [show cap K τ (n+1) = (3*K+3) * cap K τ n by unfold cap; rw [pow_succ]; ring]
  linarith [hL.mesh]

theorem store (D : Request d) (hd : D.Small f ε δ K)
    (hq : 8 * D.R ≤ q.side) (hS : Profile M f b θ S)
    (hc : Clear M S q) (hθ : θ ≤ cap K τ n) (hn : n+1 ≤ 2*K) :
    ∃ T θ', Profile M f b θ' T ∧ θ' ≤ cap K τ (n+1) ∧ S.occupied P ⊆ T.occupied P ∧
      ChangedOnly M S T (footprint M q) ∧ D.Stored M T q ε N := by
  obtain ⟨l,h,h₁,h₂,he⟩ := D.place hL.pos (hL.tau.trans_le hL.radius)
    (hL.mesh.trans hL.radius) (hL.width.2.trans hL.radius) hd hq (M.port f 0) hS.lo hS.hi
  let Y := D.quadrants f (M.port f 0) N l
  have hk : Y.card ≤ K := Finset.card_image_le.trans hd.size
  have h₃ := hL.step hθ h₂ hk
  obtain ⟨T,ht,hg,hw,hh⟩ := program hS hc h₁ hL.width.1 Y (h₃.trans (hL.bound hn))
  refine ⟨T,_,ht,h₃,hg,hw,l,fun z hz => (he z hz).1,fun z hz => ?_⟩
  obtain ⟨hx,hheight⟩ := he z hz
  have hdisp := hh _ hx
  unfold Y at hdisp
  rw [D.lit_iff,hheight] at hdisp
  exact ⟨fun h => (hdisp.1 h).imp_left (fun h => by linarith),
    fun h => hdisp.2.1 (by linarith),fun hl h => hdisp.2.2 hl (by linarith)⟩

end Limits

theorem choose_tau (ha : 0 < a) (hδ : 0 < δ) (K : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (N : ℕ) (ε : ℝ), 0 < N → 1 / (N : ℝ) ≤ τ →
      0 ≤ ε → ε ≤ τ → Limits a δ τ ε K N := by
  let τ := min δ (a/2 / (3*K+3 : ℝ) ^ (2*K))
  have ht : 0 < τ := by unfold τ; positivity
  refine ⟨τ,ht,fun N ε hN hm he hu =>
    ⟨hN,ht,hm,min_le_left _ _,⟨he,hu⟩,?_⟩⟩
  exact (le_div_iff₀' (by positivity : 0 < (3*K+3 : ℝ) ^ (2*K))).mp (min_le_right _ _)

end RieszBases.Cuts
