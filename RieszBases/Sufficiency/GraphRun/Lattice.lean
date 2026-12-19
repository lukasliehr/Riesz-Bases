module

public import RieszBases.Sufficiency.Geometry.Reset

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.GraphRun

open Criterion Relations Cuts Subdivision

variable {d n N K : ℕ} {a b c δ ε η r L : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {T : Tile d}

/-! The vertical coordinate is free. Approximate prescribed offsets there,
while realizing every horizontal displacement exactly modulo the lattice. -/

theorem clear_denominators {ι : Type} [Fintype ι] {x : ι → ℝ}
    (h : ∀ i, ∃ q : ℚ, x i = q) :
    ∃ k : ℕ, 0 < k ∧ ∀ N : ℕ, 0 < N → k ∣ N →
      ∀ i, ∃ z : ℤ, x i = (N : ℝ)⁻¹ * z := by
  classical
  choose q hq using h
  refine ⟨∏ i, (q i).den,Finset.prod_pos fun i _ => (q i).den_pos,fun N hN hdiv i => ?_⟩
  have hd : (q i).den ∣ N := dvd_trans
    (Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)) hdiv
  obtain ⟨m,hm⟩ := hd
  refine ⟨(m : ℤ) * (q i).num,?_⟩
  have hp : (0 : ℝ) < (q i).den := by exact_mod_cast (q i).den_pos
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn,hq,Rat.cast_def,hm,Nat.cast_mul,
    Int.cast_mul,Int.cast_natCast]
  field_simp

theorem round_coord (hN : 0 < N) (x y : ℝ) :
    ∃ z : ℤ, |(x + (N : ℝ)⁻¹ * z) - y| ≤ (N : ℝ)⁻¹ := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  let z := ⌊(N:ℝ)*(y-x)⌋
  have hl : (N:ℝ)⁻¹ * z ≤ y-x := (inv_mul_le_iff₀ hp).mpr (Int.floor_le _)
  have hu : y-x < (N:ℝ)⁻¹ * ((z:ℝ)+1) := (lt_inv_mul_iff₀ hp).mpr
    (Int.lt_floor_add_one _)
  rw [mul_add,mul_one] at hu
  exact ⟨z,abs_le.mpr ⟨by linarith,by linarith [inv_pos.mpr hp]⟩⟩

/-- Each rounded vertical offset has positive inward sign. Later steps
have smaller inward offset so that the retained halfspaces are nested. -/
theorem offsets (hL : 0 < L) (s : ℝ) (hs : |s| = 1) (p : Fin n → ℝ) (v : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ z : Fin n → ℤ,
      let e := fun i : Fin n => (i.val:ℝ)*v + (N:ℝ)⁻¹ * z i - p i
      (∀ i, |e i| ≤ L/2 ∧ L/4 ≤ -s * e i) ∧
      (∀ i j, i.val+1 = j.val → -s * e j ≤ -s * e i) := by
  let b := L / 4 / ((n:ℝ)+1)
  have hb : 0 < b := by unfold b; positivity
  have hw : ((n:ℝ)+1)*b = L/4 := mul_div_cancel₀ _ (by positivity)
  have ht : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hb)),eventually_gt_atTop 0]
    with N hn hN
  change (N:ℝ)⁻¹ < b / 2 at hn
  let u := fun i : Fin n => L/4 + ((n:ℝ)-i.val)*b
  choose z hz using fun i : Fin n => round_coord hN ((i.val:ℝ)*v) (p i - s * u i)
  let e := fun i : Fin n => (i.val:ℝ)*v + (N:ℝ)⁻¹ * z i - p i
  have hss : s*s = 1 := by rw [← sq,← sq_abs,hs,one_pow]
  have he (i) : |(-s * e i) - u i| < b/2 := by
    have hh := (hz i).trans_lt hn
    rw [show -s * e i - u i =
      -s * (((i.val:ℝ)*v + (N:ℝ)⁻¹ * z i) - (p i - s * u i)) by
        dsimp [e]; linear_combination u i * hss,
      abs_mul,abs_neg,hs,one_mul]
    exact hh
  refine ⟨z,?_⟩
  change (∀ i, |e i| ≤ L/2 ∧ L/4 ≤ -s * e i) ∧ _
  constructor
  · intro i
    have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    have h₁ := mul_le_mul_of_nonneg_right hi hb.le
    have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hb.le
    have hh := abs_lt.mp (he i)
    unfold u at hh
    have hl : L/4 ≤ -s * e i := by linarith
    have hu : -s * e i ≤ L/2 := by linarith
    have eq : |-s * e i| = |e i| := by rw [abs_mul,abs_neg,hs,one_mul]
    exact ⟨by rw [← eq, abs_of_nonneg (by linarith : 0 ≤ -s * e i)]; exact hu,hl⟩
  · intro i j hij
    change -s * e j ≤ -s * e i
    have hj : (i.val:ℝ)+1 = j.val := by exact_mod_cast hij
    have hh := (abs_lt.mp (he j)).2
    have hg := (abs_lt.mp (he i)).1
    unfold u at hh hg
    rw [← hj] at hh
    linarith

structure Position (h : T.Graph B) (p t : Space d) (L : ℝ) : Prop where
  fixed : ∀ i, i ≠ h.k → t i = p i
  close : |t h.k - p h.k| ≤ L/2
  depth : |h.normal h.k| * (L/4) ≤ 1 - ⟪h.normal,t⟫

theorem translations (h : T.Graph B) (hL : 0 < L) (p : Fin n → Space d)
    (hp : ∀ i, ⟪h.normal,p i⟫ = 1)
    (hq : ∀ i j k, k ≠ h.k → ∃ q : ℚ, p j k - p i k - T.delta k = q) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ N : ℕ in atTop, m ∣ N →
      ∃ t : Fin n → Space d, (∀ i, Position h (p i) (t i) L) ∧
        ∀ i j, i.val+1 = j.val → ⟪h.normal,t i⟫ ≤ ⟪h.normal,t j⟫ ∧
          ∃ z, t j - t i = T.delta + scaled N z := by
  let s := h.normal h.k / |h.normal h.k|
  have hs : |s| = 1 := by unfold s; rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr h.nz)]
  have he : |h.normal h.k| * s = h.normal h.k := mul_div_cancel₀ _ (abs_ne_zero.mpr h.nz)
  let x := fun w : Fin n × Fin n × {k // k ≠ h.k} =>
    p w.2.1 w.2.2.val - p w.1 w.2.2.val - T.delta w.2.2.val
  obtain ⟨m,hm,hden⟩ := clear_denominators (x := x)
    (fun w => hq _ _ _ w.2.2.property)
  refine ⟨m,hm,?_⟩
  filter_upwards [offsets hL s hs (fun i => p i h.k) (T.delta h.k),eventually_gt_atTop 0]
    with N hz hN hdiv
  obtain ⟨z,hz⟩ := hz
  let e := fun i : Fin n => (i.val:ℝ)*T.delta h.k + (N:ℝ)⁻¹ * z i - p i h.k
  let t := fun i => p i + e i • dir h.k
  have hf (i k) (hk : k ≠ h.k) : t i k = p i k := by simp [t,dir,hk]
  have hv (i) : t i h.k = (i.val:ℝ)*T.delta h.k + (N:ℝ)⁻¹ * z i := by
    simp [t,e,dir]
  have hd (i) : 1 - ⟪h.normal,t i⟫ = |h.normal h.k| * (-s * e i) := by
    unfold t; rw [inner_add_right,hp,real_inner_smul_right,inner_dir,
      ← mul_assoc,mul_neg,he]
    ring
  refine ⟨t,fun i => ⟨hf i,by rw [hv]; exact (hz.1 i).1,by
    rw [hd]; exact mul_le_mul_of_nonneg_left (hz.1 i).2 (abs_nonneg _)⟩,fun i j hij => ⟨?_,?_⟩⟩
  · have hh := mul_le_mul_of_nonneg_left (hz.2 i j hij) (abs_nonneg (h.normal h.k))
    rw [← hd,← hd] at hh
    linarith
  · have aux (k : Fin d) : ∃ w : ℤ, (t j - t i) k = T.delta k + (N:ℝ)⁻¹ * w := by
      rw [PiLp.sub_apply]
      by_cases hk : k = h.k
      · subst k
        have hj : (i.val:ℝ) + 1 = j.val := by exact_mod_cast hij
        exact ⟨z j-z i,by rw [hv,hv,← hj,Int.cast_sub]; ring⟩
      obtain ⟨w,hw⟩ := hden N hN hdiv (i,j,⟨k,hk⟩)
      change p j k - p i k - T.delta k = _ at hw
      exact ⟨w,by rw [hf _ _ hk,hf _ _ hk]; linarith⟩
    choose w hw using aux
    exact ⟨w,by ext k; rw [PiLp.add_apply,scaled_apply]; exact hw k⟩

end RieszBases.Construction.GraphRun
