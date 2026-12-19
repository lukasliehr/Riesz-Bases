module

public import RieszBases.Sufficiency.Enlargement.Assembly
public import RieszBases.Sufficiency.GraphRun.Law

@[expose] public section

/-!
# Choosing the budgets and composing the two runs

First choose the small starting cube and the decomposition. Next fix
the radius and count bounds shared by the two runs. For any requested
resolution choose the cut width, then choose a sufficiently large
multiple of both required denominators. The charge at the interface
cancels exactly.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise

noncomputable section
namespace RieszBases.Construction

open Criterion Cuts Subdivision

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {η ρ a b c : ℝ}

private theorem choose_start (hd : 3 ≤ d) (C : Centers B η) (ha : 0 < a) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ b ≤ a/2 ∧ 4*b ≤ min (4*η) (5*a) ∧
      Decomposition.qBudget (B := B) (ρ := (b/2)^(d-1)) b +
        ((2*d : ℕ) * b^(d-1) + c/2) ≤ c := by
  let f := fun t : ℝ => Decomposition.qBudget (B := B) (ρ := (t/2)^(d-1)) t +
    ((2*d : ℕ) * t^(d-1) + c/2)
  have he : Continuous f := by unfold f Decomposition.qBudget; fun_prop
  have hf : f 0 < c := by
    have hn : d-1 ≠ 0 := by omega
    simp [f,Decomposition.qBudget,hn]
    linarith
  have ht := he.continuousAt.eventually_lt continuousAt_const hf
  have hs : ∀ᶠ t : ℝ in 𝓝 0, t < min (a/2) η :=
    gt_mem_nhds (lt_min (by positivity) C.pos)
  obtain ⟨b,⟨hb,h₁⟩,h₂⟩ :=
    (((ht.and hs).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)))).exists
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₁
  exact ⟨b,h₂,h₃.le,le_min (by linarith) (by linarith),hb.le⟩

private theorem all_diam (hd : 3 ≤ d) (hb : 0 < b)
    (D : Decomposition B ((b/2)^(d-1))) (i : Fin D.q) : 2 * D.qDiam i ≤ b := by
  have hi : D.qDiam i ^ (d-1) < (b/2) ^ (d-1) :=
    (Finset.single_le_sum (f := fun j => (D.Q j).size)
      (fun j _ => (D.Q j).size_nonneg) (Finset.mem_univ i)).trans_lt D.budget
  have h := (pow_lt_pow_iff_left₀ (show 0 ≤ D.qDiam i from Metric.diam_nonneg)
    (by positivity : 0 ≤ b/2) (by omega : d-1 ≠ 0)).mp hi
  linarith

private theorem large_multiple {τ : ℝ} (hτ : 0 < τ) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {p : ℕ → Prop} (hp : ∀ᶠ N in atTop, p N) :
    ∃ N : ℕ, 0 < N ∧ k ∣ N ∧ m ∣ N ∧ 1 / (N : ℝ) ≤ τ ∧ p N := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 hp
  obtain ⟨r,hr⟩ := exists_nat_ge (1/τ)
  let t := n+r+1
  let N := k * m * t
  have ht : 0 < t := by unfold t; omega
  have hN : 0 < N := by unfold N; positivity
  have hu : t ≤ N := Nat.le_mul_of_pos_left t (Nat.mul_pos hk hm)
  have h₁ : 1/τ ≤ (N : ℝ) := hr.trans (Nat.cast_le.mpr ((show r ≤ t by unfold t; omega).trans hu))
  have h₂ : 1 / (N : ℝ) ≤ τ :=
    (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by
      rw [mul_comm]; exact (div_le_iff₀ hτ).mp h₁)
  exact ⟨N,hN,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _,h₂,hn N ((by unfold t; omega : n ≤ t).trans hu)⟩

private theorem joined_plan {C : Centers B η} (D : Decomposition B ρ)
    (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) (hb' : b ≤ a/2)
    (hcost : Decomposition.qBudget (B := B) (ρ := ρ) b +
      ((2*d : ℕ) * b^(d-1) + c/2) ≤ c)
    (hsmall : 2 * D.qDiam D.qLast ≤ b) (hQ : D.QRun C a b)
    (hG : ∀ {a c r R : ℝ}, 0 < a → 0 < c → 0 < r → 0 < R →
      GraphRun.GRun D C a c r R Finset.univ) :
    ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ ∀ τ : ℝ, 0 < τ →
      ∀ k : ℕ, 0 < k → HasPlan C a c δ K τ k := by
  obtain ⟨r,hr,δ₀,hδ₀,K₀,hQ⟩ := hQ
  obtain ⟨δ₁,hδ₁,K₁,m,hm,hG⟩ := hG ha (by positivity : 0 < c/2) hr hb
  let K := max K₀ (D.qCount + K₁)
  let δ := min δ₀ δ₁
  refine ⟨δ,K,lt_min hδ₀ hδ₁,?_⟩
  intro τ hτ k hk
  have hτ' : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < τ :=
    Eventually.and self_mem_nhdsWithin ((gt_mem_nhds hτ).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε,hQ,hε,hε'⟩ := (hQ.and hτ').exists
  obtain ⟨N,hN,hk',hm',hmesh,hQ,hG⟩ := large_multiple hτ hk hm (hQ.and hG)
  obtain ⟨U,t,hball,hU,_,h₁⟩ := hQ K (le_max_left _ _) δ (min_le_left _ _)
  obtain ⟨V,hV,h₂⟩ := hG hm' K δ (min_le_right _ _) ε hε.le U t hball
    (hU.trans (cube0_mono hsmall))
  have h₃ := h₁.append h₂ (GraphRun.Family.separateQ D Finset.univ)
  have h₄ := h₃.enlarge (Set.Subset.refl _) (le_max_right K₀ _) hcost
  obtain ⟨J,L,R,hvalid,hbudget,hresult⟩ := h₄.plan hV le_rfl
  refine ⟨N,hN,hk',hmesh,b,ε,hb,hb',hε.le,hε'.le,J,L,R,hvalid,hbudget,?_⟩
  rw [hresult,← D.cost N hN]
  abel

theorem plans_of_decompositions (hd : 3 ≤ d) (C : Centers B η)
    (hD : ∀ ρ : ℝ, 0 < ρ → Nonempty (Decomposition B ρ))
    (hG : ∀ {ρ : ℝ} (D : Decomposition B ρ) {a c r R : ℝ},
      0 < a → 0 < c → 0 < r → 0 < R → GraphRun.GRun D C a c r R Finset.univ) :
    Plans C := by
  intro a ha c hc
  obtain ⟨b,hb,hb',hs,hcost⟩ := choose_start hd C ha hc
  obtain ⟨D⟩ := hD ((b/2)^(d-1)) (by positivity)
  have hsmall := all_diam hd hb D
  have hQ := D.qRun C (by omega) hb hsmall hs
  exact joined_plan D ha hc hb hb' hcost (hsmall _) hQ (fun h₁ h₂ h₃ h₄ =>
    hG D h₁ h₂ h₃ h₄)

end RieszBases.Construction
