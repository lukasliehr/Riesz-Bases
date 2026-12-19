module

public import RieszBases.Sufficiency.Enlargement.Windows

@[expose] public section

/-!
# Cost of the enlarged tile sequence
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision.Decomposition

open Criterion Relations Cuts

variable {d q N K : ℕ} {P : Set (Space d)} {B : Normal P} {ρ ε a b η : ℝ} (D : Decomposition B ρ)

private theorem before_sum (hb : 0 ≤ b) {f : Fin q → ℝ} (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    ∑ i, (before b f i)^k ≤ b^k + ∑ i, (f i)^k := by
  let g := Fin.cons (α := fun _ => ℝ) b f
  have he := Fin.sum_univ_castSucc (fun i : Fin (q+1) => (g i)^k)
  have he' := Fin.sum_univ_succ (fun i : Fin (q+1) => (g i)^k)
  have hn : ∀ i, 0 ≤ g i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hb
    · simpa only [g,Fin.cons_succ] using hf j
  have h := le_add_of_nonneg_right (a := ∑ i : Fin q, (g i.castSucc)^k)
    (pow_nonneg (hn (Fin.last q)) k)
  exact h.trans_eq (he.symm.trans (he'.trans (by simp [g])))

theorem radius_sum (hb : 0 < b) :
    ∑ i, (D.radius b i)^(d-1) ≤ 4^(d-1) * (b^(d-1)+2*ρ) := by
  have hd : ∀ i, 0 ≤ D.qDiam i := fun _ => Metric.diam_nonneg
  have hp (i : Fin D.q) : 0 ≤ before b D.qDiam i := by
    rcases before_cases i with h | ⟨j,h⟩
    · rw [before_zero _ _ h]; exact hb.le
    rw [before_next _ _ h]; exact hd _
  simp only [radius, mul_pow, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : ∑ i, (max (before b D.qDiam i) (D.qDiam i))^(d-1) ≤
      ∑ i, ((before b D.qDiam i)^(d-1) + (D.qDiam i)^(d-1)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_total (before b D.qDiam i) (D.qDiam i) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (hp i) _)
    rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg (hd i) _)
  rw [Finset.sum_add_distrib] at he
  have hD : ∑ i, (D.qDiam i)^(d-1) < ρ := D.budget
  linarith [before_sum hb.le hd (d-1)]

theorem radius_lower (hd : 1 ≤ d) (b : ℝ) : ∃ δ > 0, ∀ i, δ ≤ D.radius b i := by
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ < D.radius b i :=
    eventually_all.mpr fun i => (gt_mem_nhds (D.radius_pos hd i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,h,hδ⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨δ,hδ,fun i => (h i).le⟩


namespace Positions

variable {D} {E : D.Enlarged K ε} {anchor : Space d} (L : Positions E N anchor)

theorem card_sum (b : ℝ) :
    ∑ i, (L.op b i).tests.card ≤ D.qCount := by
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 2*d*B.D.card)
    (fun i _ => E.card i)).trans ?_
  simp [qCount]

theorem cost_sum (hb : 0 < b) :
    ∑ i, (L.op b i).cost ≤ qBudget (B := B) (ρ := ρ) b := by
  unfold qBudget
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.radius_sum hb) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : 0 ≤ D.radius b i :=
    mul_nonneg (by norm_num) (le_max_of_le_right Metric.diam_nonneg)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast E.card i) (pow_nonneg hi _)

def nextTranslation (i : Fin D.q) :=
  L.t i + ((D.Q i).delta + scaled N (L.m i))

theorem amount_sum (C : Centers B η) {δ : ℝ} {K' : ℕ} (hN : 0 < N)
    (hl : ∀ i, (L.op b i).Legal C a δ ε K') :
    ∑ i, (L.op b i).amount N =
      (∑ i, (D.Q i).cost P N) - tcharge N (L.nextTranslation D.qLast) (L.dst D.qLast) := by
  let i₀ : Fin D.q := ⟨0,D.pos⟩
  have he := (L.sequence b).amount_sum D.pos hN (L.src_bounded b) hl L.nextTranslation
    (L.t i₀) (L.nextTranslation D.qLast) (fun i hi => congrArg L.t (Fin.ext hi))
    (fun i j h => L.next i j h) (fun i h => congrArg L.nextTranslation (Fin.ext
      (by have := D.last_val; omega)))
  rw [he, tcharge_boxStep hN _ (boxStep_cube0 _ _), zero_sub, sub_eq_neg_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change changeCost N (L.nextTranslation i - L.t i) (move (L.t i) (L.dst i)) = _
  rw [nextTranslation, add_sub_cancel_left, L.moved_dst]
  exact E.change i hN _

end Positions

end RieszBases.Construction.Subdivision.Decomposition
