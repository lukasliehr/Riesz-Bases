module

public import RieszBases.Sufficiency.Subdivision.Defs

@[expose] public section

/-!
# Triangular coordinate charts for faces

Coordinates are considered in order. A retained coordinate is changed
using a tangent vector which is zero in all earlier coordinates. This
gives both a projection onto the tangent space and a triangular dependence
estimate without any choice of coordinates on the abstract face.
-/

open Filter Topology MeasureTheory Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ}

structure Chart (V : Submodule ℝ (Space d)) where
  keep : Finset (Fin d)
  proj : Space d →ₗ[ℝ] Space d
  mem : ∀ x, proj x ∈ V
  fix : ∀ x ∈ V, proj x = x
  kept : ∀ x i, i ∈ keep → proj x i = x i
  earlier : ∀ i, i ∉ keep → ∀ x, (∀ j ∈ keep, j < i → x j = 0) → proj x i = 0

private structure PartialChart (V : Submodule ℝ (Space d)) (k : ℕ) where
  keep : Finset (Fin d)
  below : ∀ i ∈ keep, i.val < k
  proj : Space d →ₗ[ℝ] Space d
  mem : ∀ x, proj x ∈ V
  fix : ∀ x ∈ V, ∀ i : Fin d, i.val < k → proj x i = x i
  kept : ∀ x i, i ∈ keep → proj x i = x i
  earlier : ∀ i : Fin d, i.val < k → i ∉ keep → ∀ x,
    (∀ j ∈ keep, j < i → x j = 0) → proj x i = 0
  zero : ∀ x, (∀ i ∈ keep, x i = 0) → proj x = 0

variable {V : Submodule ℝ (Space d)} {k : ℕ}

private theorem nextChart (p : PartialChart V k) (hk : k < d) :
    Nonempty (PartialChart V (k+1)) := by
  let i : Fin d := ⟨k,hk⟩
  have hi : i.val = k := rfl
  by_cases he : ∃ v ∈ V, (∀ j : Fin d, j < i → v j = 0) ∧ v i = 1
  · obtain ⟨v,hv,hv₀,hv₁⟩ := he
    let L : Space d →ₗ[ℝ] Space d := {
      toFun := fun x => p.proj x + (x i - p.proj x i) • v
      map_add' := by
        intro x y
        simp only [map_add,PiLp.add_apply]
        module
      map_smul' := by
        intro c x
        simp only [map_smul,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
        module }
    have hL (x : Space d) : L x ∈ V := V.add_mem (p.mem _) (V.smul_mem _ hv)
    have hlast (x : Space d) : L x i = x i := by
      change p.proj x i + (x i - p.proj x i) * v i = _
      rw [hv₁,mul_one,add_sub_cancel]
    have hprev (x : Space d) (j : Fin d) (hj : j.val < k) : L x j = p.proj x j := by
      change p.proj x j + (x i - p.proj x i) * v j = _
      rw [hv₀ j hj,mul_zero,add_zero]
    refine ⟨⟨insert i p.keep,?_,L,hL,?_,?_,?_,?_⟩⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (p.below _ hj)
    · intro x hx j hj
      by_cases hj' : j = i
      · subst j; exact hlast x
      have hlt : j.val < k := by
        have hne : j.val ≠ i.val := mt Fin.ext hj'
        omega
      exact (hprev x j hlt).trans (p.fix x hx j hlt)
    · intro x j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hlast x
      exact (hprev _ _ (p.below _ hj)).trans (p.kept _ _ hj)
    · intro j hj hnot x hx
      have hne : j.val ≠ i.val := fun h => hnot (Finset.mem_insert.mpr (.inl (Fin.ext h)))
      have hlt : j.val < k := by omega
      rw [hprev x j hlt]
      exact p.earlier _ hlt (fun h => hnot (Finset.mem_insert_of_mem h)) x
        (fun a ha => hx a (Finset.mem_insert_of_mem ha))
    · intro x hx
      have hz := p.zero x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      change p.proj x + (x i - p.proj x i) • v = 0
      rw [hz,hx i (Finset.mem_insert_self _ _),PiLp.zero_apply,sub_zero,zero_smul,add_zero]
  · have hlast (x : Space d) (hx : x ∈ V) : p.proj x i = x i := by
      by_contra hn
      let v := p.proj x - x
      have hvi : v i ≠ 0 := sub_ne_zero.mpr hn
      refine he ⟨(v i)⁻¹ • v,V.smul_mem _ (V.sub_mem (p.mem _) hx),?_,?_⟩
      · intro j hj
        change (v i)⁻¹ * (p.proj x j - x j) = 0
        rw [p.fix _ hx _ hj,sub_self,mul_zero]
      exact inv_mul_cancel₀ hvi
    refine ⟨⟨p.keep,fun _ hj => Nat.lt_succ_of_lt (p.below _ hj),p.proj,p.mem,?_,p.kept,?_,
      p.zero⟩⟩
    · intro x hx j hj
      rcases Nat.lt_succ_iff.mp hj |>.lt_or_eq with h | h
      · exact p.fix x hx _ h
      have hji : j = i := Fin.ext h
      rw [hji,hlast x hx]
    · intro j hj hnot x hx
      rcases Nat.lt_succ_iff.mp hj |>.lt_or_eq with h | h
      · exact p.earlier _ h hnot x hx
      have hji : j = i := Fin.ext h
      subst j
      rw [p.zero x (fun z hz => hx z hz (p.below _ hz)),PiLp.zero_apply]

theorem chart_exists (V : Submodule ℝ (Space d)) : Nonempty (Chart V) := by
  have hall (j : ℕ) (hj : j ≤ d) : Nonempty (PartialChart V j) := by
    induction j with
    | zero =>
      exact ⟨⟨∅,by simp,0,fun _ => V.zero_mem,by simp,by simp,by simp,by simp⟩⟩
    | succ j ih => exact nextChart (ih (by omega)).some hj
  obtain ⟨p⟩ := hall d le_rfl
  exact ⟨⟨p.keep,p.proj,p.mem,fun x hx => by ext i; exact p.fix x hx i i.isLt,
    p.kept,fun i => p.earlier i i.isLt⟩⟩

namespace Chart

variable (C : Chart V)

theorem proj_eq_of_kept {x y : Space d} (h : ∀ i ∈ C.keep, x i = y i) :
    C.proj x = C.proj y := by
  ext i
  by_cases hi : i ∈ C.keep
  · rw [C.kept _ _ hi,C.kept _ _ hi,h i hi]
  have he := C.earlier i hi (x-y) fun j hj _ => sub_eq_zero.mpr (h j hj)
  rw [map_sub,PiLp.sub_apply,sub_eq_zero] at he
  exact he

def scale : ℝ := 4 * (‖C.proj.toContinuousLinearMap‖ * (d+1 : ℝ) + 1)

theorem scale_ge : 4 ≤ C.scale := by
  unfold scale
  have h : 0 ≤ ‖C.proj.toContinuousLinearMap‖ * (d+1 : ℝ) := by positivity
  linarith

theorem bound_earlier {M r : ℝ} (hM : C.scale ≤ M) (hr : 0 ≤ r)
    (x : Space d) (hx : x ∈ V) (i : Fin d) (hi : i ∉ C.keep)
    (h : ∀ j ∈ C.keep, j < i → |x j| ≤ r) :
    |x i| ≤ M / 4 * r := by
  classical
  let y : Space d := WithLp.toLp 2 fun j => if j ∈ C.keep ∧ j < i then x j else 0
  have he : x i = C.proj y i := by
    have hh := C.earlier i hi (x-y) (fun j hj hji => by simp [y,hj,hji])
    rwa [map_sub,PiLp.sub_apply,C.fix _ hx,sub_eq_zero] at hh
  have hn : Near r y 0 := by
    intro j
    simp only [y,PiLp.zero_apply,sub_zero]
    split_ifs with hj
    · exact h j hj.1 hj.2
    simpa using hr
  have hnorm := hn.bound hr
  rw [dist_zero_right] at hnorm
  rw [he]
  refine (abs_coord_le_norm _ _).trans ((C.proj.toContinuousLinearMap.le_opNorm y).trans ?_)
  refine (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold scale at hM; linarith) hr

end Chart

end RieszBases.Construction.Subdivision
