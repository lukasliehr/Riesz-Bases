module

public import RieszBases.Sufficiency.Relations.Core

@[expose] public section

/-!
# Two protected sites per signed coordinate

The upper sites are rounded tangentially and moved inward by a in the
normal coordinate. Their negatives give the lower sites. A protected
neighborhood excludes the exterior points used by the later cuts.
-/

open Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion Relations

variable {N d : ℕ} {a r η : ℝ} {P Z : Set (Space d)}

/-- Geometric data chosen before a and N. -/
structure Guards (P Z : Set (Space d)) (η : ℝ) where
  center : Fin d → Bool → Space d
  face : ∀ k b, center k b k = 1
  margin : ∀ k b j, j ≠ k → |center k b j| ≤ 1 - 4*η
  inside : ∀ k b (z : Space d), (∀ j, |z j - center k b j| ≤ 2*η) → z k ≤ 1 → z ∈ P
  protectedSite : ∀ k b (z : Space d), (∀ j, |z j - center k b j| ≤ 2*η) → z ∈ Z → z ∈ P
  separate : ∀ k (z : Space d), (∀ j, |z j - center k false j| ≤ 2*η) →
    (∀ j, |z j - center k true j| ≤ 2*η) → False

/-- Two lattice sites on each upper supporting plane. -/
structure Sites (N : ℕ) (P Z : Set (Space d)) (η a : ℝ) where
  site : Fin d → Bool → Index d
  height : ∀ k b, scaled N (site k b) k = 1-a
  side : ∀ k b j, j ≠ k → |scaled N (site k b) j| < 1-a
  safe : ∀ k b x, x ∈ cube0 d a → x + scaled N (site k b) ∈ P
  avoid : ∀ k b x, x ∈ cube0 d η → a < x k → scaled N (site k b) + x ∉ Z
  sep : ∀ k x, x ∈ cube0 d η → ∀ y, y ∈ cube0 d η →
    scaled N (site k false) + x ≠ scaled N (site k true) + y

theorem Guards.round (H : Guards P Z η) (s : Scale N r η a) (k : Fin d) (b : Bool) :
    ∃ m : Index d, scaled N m k = 1-a ∧ ∀ j, |scaled N m j - H.center k b j| ≤ a := by
  obtain ⟨l,hl⟩ := s.exactHeight
  obtain ⟨m,hm,_⟩ := round_lattice s.npos (H.center k b) 0
  let m' := Function.update m k ((N : ℤ)-l)
  have he : scaled N m' k = 1-a := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast s.npos.ne'
    rw [scaled_apply,show m' k = _ from Function.update_self _ _ _,Int.cast_sub,
      Int.cast_natCast,hl,mul_sub,inv_mul_cancel₀ hn,inv_mul_cancel_left₀ hn]
  refine ⟨m',he,fun j => ?_⟩
  by_cases hj : j = k
  · rw [hj,he,H.face,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos s.apos]
  · have hh : scaled N m' j = scaled N m j := by
      rw [scaled_apply,scaled_apply,show m' j = m j from Function.update_of_ne hj _ _]
    rw [hh]
    exact (hm j).trans s.mesh

theorem Guards.sites (H : Guards P Z η) (B : Body P r) (s : Scale N r η a) :
    Nonempty (Sites N P Z η a) := by
  choose v ht hm using H.round s
  have ha : a ≤ η := by linarith [s.lt_eta B.le,s.apos]
  have near (k : Fin d) (b : Bool) (x : Space d) (hx : x ∈ cube0 d η) (j : Fin d) :
      |(scaled N (v k b) + x) j - H.center k b j| ≤ 2*η := by
    rw [PiLp.add_apply,add_sub_right_comm]
    exact (abs_add_le _ _).trans (by linarith [hm k b j,hx j])
  refine ⟨⟨v,ht,?_,?_,?_,?_⟩⟩
  · intro k b j hj
    have h := abs_add_le (scaled N (v k b) j - H.center k b j) (H.center k b j)
    rw [sub_add_cancel] at h
    linarith [H.margin k b j hj,hm k b j,s.eta]
  · intro k b x hx
    rw [add_comm]
    apply H.inside k b _ (near k b x (cube0_mono ha hx))
    rw [PiLp.add_apply,ht]
    linarith [(abs_le.mp (hx k)).2]
  · intro k b x hx h1 h2
    have h := (abs_le.mp (B.outer (H.protectedSite k b _ (near k b x hx) h2) k)).2
    rw [PiLp.add_apply,ht] at h
    linarith
  · intro k x hx y hy he
    exact H.separate k _ (near k false x hx) (he.symm ▸ near k true y hy)

/-- Nonzero core and protected points, with the opposite sites included. -/
def Sites.points (S : Sites N P Z η a) : Set (Index d) :=
  {m | m ≠ 0 ∧ (m ∈ core N P a ∨ ∃ k b, m = S.site k b ∨ m = -S.site k b)}

theorem Sites.safe_point (S : Sites N P Z η a) (B : Body P r) {m : Index d}
    (hm : m ∈ S.points) : ∀ x ∈ cube0 d a, x + scaled N m ∈ P := by
  rcases hm.2 with hm | ⟨k,b,rfl|rfl⟩
  · exact hm.1
  · exact S.safe k b
  · intro x hx
    simpa [Relations.scaled_neg,add_comm] using B.sym _ (S.safe k b (-x) (cube0_neg hx))

theorem Sites.neg (S : Sites N P Z η a) (B : Body P r) {m : Index d}
    (hm : m ∈ S.points) : -m ∈ S.points := by
  refine ⟨neg_ne_zero.mpr hm.1,?_⟩
  rcases hm.2 with hm | ⟨k,b,rfl|rfl⟩
  · exact Or.inl (B.core_neg hm)
  · exact Or.inr ⟨k,b,Or.inr rfl⟩
  · exact Or.inr ⟨k,b,Or.inl (neg_neg _)⟩

theorem Sites.inside (S : Sites N P Z η a) (B : Body P r) (s : Scale N r η a)
    {m : Index d} (hm : m ∈ S.points) : scaled N m ∈ P := by
  simpa only [zero_add] using S.safe_point B hm 0 (cube0_zero s.apos.le)

theorem Sites.finite (S : Sites N P Z η a) (B : Body P r) (s : Scale N r η a) :
    S.points.Finite :=
  (finite_scaled s.npos).subset fun _ hm => B.outer (S.inside B s hm)

theorem Sites.mem (S : Sites N P Z η a) (B : Body P r) (s : Scale N r η a) (k : Fin d) (b : Bool) :
    S.site k b ∈ S.points := by
  refine ⟨?_,Or.inr ⟨k,b,Or.inl rfl⟩⟩
  intro hz
  have h := S.height k b
  rw [hz,scaled_zero,PiLp.zero_apply] at h
  linarith [s.lt_r B.pos,B.le]

theorem Sites.upper (S : Sites N P Z η a) (B : Body P r) (s : Scale N r η a)
    {m : Index d} (hm : m ∈ S.points) (k : Fin d) :
    scaled N m k ≤ 1-a ∧ (scaled N m k = 1-a → m = S.site k false ∨ m = S.site k true) := by
  have hlt : 0 < 1-a := by linarith [s.lt_r B.pos,B.le]
  rcases hm.2 with hm | ⟨j,b,rfl|rfl⟩
  · have h := (abs_lt.mp (hm.2 k)).2
    exact ⟨h.le,fun he => (h.ne he).elim⟩
  · by_cases hj : k = j
    · subst k
      exact ⟨(S.height _ _).le,fun _ => by cases b <;> simp⟩
    · have h := (abs_lt.mp (S.side j b k hj)).2
      exact ⟨h.le,fun he => (h.ne he).elim⟩
  · have hl : scaled N (-S.site j b) k < 1-a := by
      rw [Relations.scaled_neg,PiLp.neg_apply]
      by_cases hj : k = j
      · rw [hj,S.height]; linarith
      · linarith [(abs_lt.mp (S.side j b k hj)).1]
    exact ⟨hl.le,fun he => (hl.ne he).elim⟩

end RieszBases.Construction
