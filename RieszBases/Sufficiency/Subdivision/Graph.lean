module

public import RieszBases.Sufficiency.Subdivision.Codimension
public import RieszBases.Sufficiency.Subdivision.Form

@[expose] public section

/-!
# Graph boxes from the last-dimensional faces
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision.Form

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M h : ℝ} {p : Space d}
  {s : Finset (Placed T M)} {U : Tile d}
  (f : Form s A p U h) {θ : ℝ} (j : f.Key) (hθ : 1 < θ) (hθ' : θ < 2)

include hθ' in
theorem graph (hc : d-1 ≤ (chart A).keep.card) :
    Nonempty ((f.boxAt j θ hθ).Graph B) := by
  obtain ⟨k,hk,hkeep⟩ := unique_omitted f.relevant hc
  obtain ⟨n,hn,ho,ha⟩ := f.relevant.2
  obtain ⟨hnk,hu⟩ := only_normal f.relevant hkeep ha
  refine ⟨⟨n,hn,ho,k,hnk,?_,?_⟩⟩
  · intro x hx m hm hne
    exact (f.safety j hθ hθ' hx).1 _ (T.normal_mem hm) fun h => hne (hu m h)
  intro x hx
  let c := f.center j
  let z := (chart A).proj (x-c)
  have hz : z ∈ tangent A := (chart A).mem _
  have hb (i : Fin d) (hi : i ∈ (chart A).keep) : |z i| ≤ 2 * radius M h i := by
    unfold z
    rw [(chart A).kept _ _ hi,PiLp.sub_apply]
    exact f.outer j hθ hθ' x hx i
  have he : |z k| + h ≤ radius M h k := dependent_bound f.large f.scale f.pos hz hb hk
  have h₀ : |z k| < radius M h k := by linarith [f.pos]
  have hs : Safe s A (c+z) := by
    apply f.nearby f.large (f.mid_mem j)
    intro i
    change |c i + z i - c i| ≤ _
    rw [add_sub_cancel_left]
    by_cases hi : i = k
    · subst i; linarith [f.rpos k]
    exact hb i (hkeep _ hi)
  have hside := no_side f.relevant hkeep k
  have hl := hs.1 _ (T.low_mem k) hside.1
  have hh := hs.1 _ (T.high_mem k) hside.2
  simp only [inner_neg_left,dir_inner,neg_lt_neg_iff,PiLp.add_apply] at hl hh
  have ht := abs_lt.mp (h₀.trans_le (le_mul_of_one_le_left (f.rpos _).le hθ.le))
  refine ⟨c k + z k,?_,?_⟩
  · simp only [boxAt,hk,ite_false,mem_Ioo,max_lt_iff,lt_min_iff]
    change (T.lo k < c k + z k ∧ c k - θ * radius M h k < c k + z k) ∧
      c k + z k < T.hi k ∧ c k + z k < c k + θ * radius M h k
    exact ⟨⟨hl,by linarith⟩,hh,by linarith⟩
  have hxz : x + (c k + z k - x k) • dir k = c + z := by
    ext i
    by_cases hi : i = k
    · subst i; simp [dir]
    have hz' : z i = x i - c i := (chart A).kept (x-c) i (hkeep i hi)
    simp [dir,hi,hz']
  have hv : ⟪n,c⟫ = 1 := (mem_active.mp ((f.openFace j).mem.2 ha)).2
  have hw : ⟪n,z⟫ = 0 := hz _ ha
  rw [hxz,inner_add_right,hv,hw,add_zero]

end RieszBases.Construction.Subdivision.Form
