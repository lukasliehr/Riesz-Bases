module

public import RieszBases.Sufficiency.Subdivision.Faces

@[expose] public section

/-!
# Codimension one

With exactly one omitted coordinate every active normal is proportional
to the oblique normal. Since the inequalities on the parent are
irredundant, no other polytope normal is active. No side of the parent
box is active either.
-/

open Filter Topology MeasureTheory Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {n : Space d}

theorem not_one_axis (hn : n ∈ B.D) (ho : Oblique n) (k : Fin d) :
    ¬∀ x : Space d, ⟪n,x⟫ = n k * x k := by
  intro he
  obtain ⟨p,hp,hp'⟩ := B.clean n hn
  obtain ⟨x,hx,hx'⟩ := B.clean _ (B.axes k)
  have h₁ := hp' _ (B.axes k) (ho k).1.symm
  have h₂ := hp' _ (B.neg _ (B.axes k)) (ho k).2.symm
  rw [dir_inner] at h₁ hx
  rw [inner_neg_left,dir_inner] at h₂
  have h₃ := hx' n hn (ho k).1
  have h₄ := hx' (-n) (B.neg _ hn) (fun h => (ho k).2 (by rw [← h,neg_neg]))
  rw [he,hx,mul_one] at h₃
  rw [inner_neg_left,he,hx,mul_one] at h₄
  have ha : |n k| < 1 := abs_lt.mpr ⟨by linarith,h₃⟩
  have hb : |p k| < 1 := abs_lt.mpr ⟨by linarith,h₁⟩
  have h := (mul_le_of_le_one_right (abs_nonneg (n k)) hb.le).trans_lt ha
  rw [← abs_mul,← he,hp,abs_one] at h
  exact lt_irrefl _ h

theorem unique_omitted (ha : T.Relevant A) (hc : d-1 ≤ (chart A).keep.card) :
    ∃ k, k ∉ (chart A).keep ∧ ∀ j, j ≠ k → j ∈ (chart A).keep := by
  classical
  have he : (chart A).keepᶜ.card = 1 := by
    rw [Finset.card_compl,Fintype.card_fin]
    have := ha.proper
    omega
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp he
  exact ⟨k,Finset.mem_compl.mp (hk.symm ▸ Finset.mem_singleton_self k),
    fun j hj => by
      by_contra h
      have := Finset.mem_compl.mpr h
      rw [hk,Finset.mem_singleton] at this
      exact hj this⟩

theorem one_residual {k : Fin d} (hk : ∀ j, j ≠ k → j ∈ (chart A).keep) (x : Space d) :
    x - (chart A).proj x = (x k - (chart A).proj x k) • dir k := by
  ext j
  by_cases hj : j = k
  · subst j; simp [dir]
  simp [dir,hj,(chart A).kept x _ (hk _ hj)]

theorem active_inner {k : Fin d} (hk : ∀ j, j ≠ k → j ∈ (chart A).keep)
    {c : Plane d} (hc : c ∈ A) (x : Space d) :
    ⟪c.1,x⟫ = (x k - (chart A).proj x k) * c.1 k := by
  have he := congrArg (fun y : Space d => ⟪c.1,y⟫) (one_residual hk x)
  change ⟪c.1,x - (chart A).proj x⟫ = ⟪c.1,_ • dir k⟫ at he
  rwa [inner_sub_right,(chart A).mem x c hc,sub_zero,real_inner_smul_right,inner_dir] at he

theorem tangent_coord (ha : T.Relevant A) {k : Fin d}
    (hk : ∀ j, j ≠ k → j ∈ (chart A).keep) (i : Fin d) :
    ∃ x ∈ tangent A, x i ≠ 0 := by
  obtain ⟨n,hn,ho,hc⟩ := ha.2
  by_cases hi : i = k
  · subst i
    by_contra! h
    apply not_one_axis hn ho k
    intro x
    have he := active_inner hk hc x
    change ⟪n,x⟫ = (x k - (chart A).proj x k) * n k at he
    rwa [h _ ((chart A).mem x),sub_zero,mul_comm] at he
  refine ⟨_,(chart A).mem (dir i),?_⟩
  rw [(chart A).kept _ _ (hk _ hi)]
  simp [dir]

theorem only_normal (ha : T.Relevant A) {k : Fin d}
    (hk : ∀ j, j ≠ k → j ∈ (chart A).keep) (hn : (n,1) ∈ A) :
    n k ≠ 0 ∧ ∀ m : Space d, (m,1) ∈ A → m = n := by
  obtain ⟨p,hp⟩ := ha.1
  have val (u : Space d) (hu : (u,1) ∈ A) :
      1 = (p k - (chart A).proj p k) * u k :=
    (mem_active.mp (hp.mem.2 hu)).2.symm.trans (active_inner hk hu _)
  have hz : (p k - (chart A).proj p k) * n k ≠ 0 := (val n hn).symm.trans_ne one_ne_zero
  refine ⟨right_ne_zero_of_mul hz,fun m hm => ?_⟩
  have he : m k = n k := mul_left_cancel₀ (left_ne_zero_of_mul hz) ((val _ hm).symm.trans (val _ hn))
  refine ext_inner_right ℝ fun x => ?_
  exact (active_inner hk hm x).trans ((congrArg ((x k - (chart A).proj x k) * ·) he).trans
    (active_inner hk hn x).symm)

theorem no_side (ha : T.Relevant A) {k : Fin d}
    (hk : ∀ j, j ≠ k → j ∈ (chart A).keep) (i : Fin d) :
    (-dir i,-T.lo i) ∉ A ∧ (dir i,T.hi i) ∉ A := by
  obtain ⟨x,hx,hxi⟩ := tangent_coord ha hk i
  constructor
  · intro h
    have he : ⟪-dir i,x⟫ = 0 := hx _ h
    rw [inner_neg_left,dir_inner,neg_eq_zero] at he
    exact hxi he
  · intro h
    have he : ⟪dir i,x⟫ = 0 := hx _ h
    exact hxi ((dir_inner x i).symm.trans he)

end RieszBases.Construction.Subdivision
