module

public import RieszBases.Necessity.Ridge.Layout

@[expose] public section

/-!
# Reflection of the four endpoint sections

The endpoints on the lower face can be read directly from the upper face
using a single center of symmetry. Each paired tail section is carried to
the other by a translation followed by negation.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

structure Extreme (K : Set (E^(n+2))) (a l r : ℝ) : Prop where
  left : (sec (sec K a) l).Nonempty
  right : (sec (sec K a) r).Nonempty
  bounds : ∀ x ∈ sec K a, l ≤ x 0 ∧ x 0 ≤ r

variable {K : Set (E^(n+2))} {a l r : ℝ}

theorem extreme_top (hs : IsConvexBody (sec K (topE K))) :
    Extreme K (topE K) (botE (sec K (topE K))) (topE (sec K (topE K))) := by
  constructor
  · obtain ⟨x,hx,h⟩ := hs.exists_botE
    refine ⟨tailE x,?_⟩
    change consE _ (tailE x) ∈ sec K _
    rwa [← h,consE_tailE]
  · obtain ⟨x,hx,h⟩ := hs.exists_topE
    refine ⟨tailE x,?_⟩
    change consE _ (tailE x) ∈ sec K _
    rwa [← h,consE_tailE]
  exact fun _ hx => ⟨hs.botE_le hx,hs.le_topE hx⟩

theorem symmetry_height (hk : IsConvexBody K) (hs : IsCentrallySymmetric K) :
    ∃ c : E^(n+2), c 0 = botE K + topE K ∧ ∀ x, x ∈ K ↔ c-x ∈ K := by
  obtain ⟨d,hd⟩ := hs
  let c := d+d
  have he (x : E^(n+2)) (hx : x ∈ K) : c-x ∈ K := by
    simpa [two_nsmul,c] using hd x hx
  refine ⟨c,?_,fun x => ⟨he x,fun h => by simpa using he _ h⟩⟩
  obtain ⟨p,hp,h₀⟩ := hk.exists_botE
  obtain ⟨q,hq,h₁⟩ := hk.exists_topE
  have h₂ := hk.le_topE (he p hp)
  have h₃ := hk.botE_le (he q hq)
  rw [PiLp.sub_apply,h₀] at h₂
  rw [PiLp.sub_apply,h₁] at h₃
  linarith

theorem reflection_sections {c : E^(n+2)} (hc : c 0 = botE K + topE K)
    (hs : ∀ x, x ∈ K ↔ c-x ∈ K) (b : ℝ) :
    sec (sec K (botE K)) b =
      (fun z => tails c - z) ⁻¹' sec (sec K (topE K)) (horizontal c - b) := by
  ext z
  have he : c - consE (botE K) (consE b z) =
      consE (topE K) (consE (horizontal c - b) (tails c - z)) := by
    refine ext_consE ?_ (ext_consE rfl rfl)
    rw [PiLp.sub_apply,hc,consE_apply_zero,consE_apply_zero]
    ring
  change consE (botE K) (consE b z) ∈ K ↔
    consE (topE K) (consE (horizontal c - b) (tails c - z)) ∈ K
  rw [hs (consE (botE K) _),he]

theorem extreme_bot {c : E^(n+2)} (hc : c 0 = botE K + topE K)
    (hs : ∀ x, x ∈ K ↔ c-x ∈ K) (ht : Extreme K (topE K) l r) :
    Extreme K (botE K) (horizontal c - r) (horizontal c - l) := by
  constructor
  · obtain ⟨z,hz⟩ := ht.right
    rw [reflection_sections hc hs,sub_sub_cancel]
    exact ⟨tails c - z, by rwa [mem_preimage,sub_sub_cancel]⟩
  · obtain ⟨z,hz⟩ := ht.left
    rw [reflection_sections hc hs,sub_sub_cancel]
    exact ⟨tails c - z, by rwa [mem_preimage,sub_sub_cancel]⟩
  intro x hx
  have hm : tailE x ∈ sec (sec K (botE K)) (x 0) := by
    change consE (x 0) (tailE x) ∈ sec K _
    rwa [consE_tailE]
  rw [reflection_sections hc hs] at hm
  have hb : consE (horizontal c - x 0) (tails c - tailE x) ∈ sec K (topE K) := hm
  have he := ht.bounds _ hb
  rw [consE_apply_zero] at he
  constructor <;> linarith

theorem vol_bot {c : E^(n+2)} (hc : c 0 = botE K + topE K)
    (hs : ∀ x, x ∈ K ↔ c-x ∈ K) (b : ℝ) :
    volume.real (sec (sec K (botE K)) (horizontal c-b)) = volume.real (sec (sec K (topE K)) b) := by
  rw [reflection_sections hc hs,sub_sub_cancel,measureReal_def,measureReal_def]
  have he : (fun z => tails c - z) ⁻¹' sec (sec K (topE K)) b =
      Neg.neg ⁻¹' ((fun z => tails c + z) ⁻¹' sec (sec K (topE K)) b) := by
    ext z; simp [sub_eq_add_neg]
  rw [he,Measure.measure_preimage_neg,measure_preimage_add]

variable {P : Poly n} {u v : ℝ} {t : E^n}

theorem fiber_translated (h : P.K = {x | consE u (consE v t) + x ∈ K}) (a b : ℝ) :
    P.fiber a b = (fun z => t+z) ⁻¹' sec (sec K (u+a)) (v+b) := by
  ext z
  change consE a (consE b z) ∈ P.K ↔ consE (u+a) (consE (v+b) (t+z)) ∈ K
  rw [h,mem_ofPred,consE_add,consE_add]

theorem vol_translated (h : P.K = {x | consE u (consE v t) + x ∈ K}) (a b : ℝ) :
    volume.real (P.fiber a b) = volume.real (sec (sec K (u+a)) (v+b)) := by
  rw [fiber_translated h,measureReal_def,measureReal_def,measure_preimage_add]

theorem Extreme.translated (e : Extreme K a l r)
    (h : P.K = {x | consE u (consE v t) + x ∈ K}) :
    SpanAt P (a-u) (l-v) (r-v) := by
  have hm (b : ℝ) (hz : (sec (sec K a) b).Nonempty) :
      ∃ x ∈ P.row (a-u), horizontal x = b-v := by
    obtain ⟨z,hz⟩ := hz
    refine ⟨consE (a-u) (consE (b-v) (z-t)),⟨?_,rfl⟩,rfl⟩
    change z-t ∈ P.fiber (a-u) (b-v)
    rw [fiber_translated h,mem_preimage]
    rwa [show t+(z-t) = z by abel,show u+(a-u) = a by ring,show v+(b-v) = b by ring]
  refine ⟨hm l e.left,hm r e.right,?_⟩
  intro x hx
  have he : tails x ∈ P.fiber (a-u) (horizontal x) := by
    change consE (a-u) (consE (horizontal x) (tails x)) ∈ P.K
    rw [← show x 0 = a-u from hx.2,split]
    exact hx.1
  rw [fiber_translated h,mem_preimage,show u+(a-u) = a by ring] at he
  have hy : consE (v+horizontal x) (t+tails x) ∈ sec K a := he
  have hb := e.bounds _ hy
  rw [consE_apply_zero] at hb
  constructor <;> linarith

end RieszBases.Ridge
