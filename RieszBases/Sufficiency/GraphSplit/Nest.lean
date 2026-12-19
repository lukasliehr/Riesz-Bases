module

public import RieszBases.Sufficiency.GraphSplit.Band

@[expose] public section

/-!
# Consecutive bands nest by moving inward
-/
open Set MeasureTheory Filter
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section
namespace RieszBases.Construction.Subdivision.Tile.Graph

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T U : Tile d}
    (h : T.Graph B) (g : U.Graph B)

theorem nests (hk : h.k = g.k) (hn : h.normal = g.normal)
    (hw : ∀ i, i ≠ h.k → T.width i = U.width i)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hlt : s < r)
    (hsub : (h.band r hr).carrier ⊆ T.carrier) :
    (h.band r hr).Nests P (g.band s hs) := by
  obtain ⟨t,ht,ht'⟩ := h.inward (sub_pos.mpr hlt)
  let v := h.point T.mid - g.point U.mid + t • dir h.k
  have move_sub : move v (g.band s hs).carrier ⊆ (h.band r hr).carrier := by
    rintro _ ⟨x,hx,rfl⟩ i
    dsimp only
    have hh := hx i
    by_cases hi : i = h.k
    · subst i
      have ht₀ := abs_lt.mp ht
      simp only [v,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,h.point_coord,
        show g.point U.mid h.k = g.height U.mid from hk.symm ▸ g.point_coord U.mid]
      simp [dir,band,hk]
      simp [band,hk] at hh
      constructor <;> linarith
    · have hi' : i ≠ g.k := by rwa [← hk]
      simp [band,hi'] at hh
      simp [v,band,hi,dir,h.point_other _ hi,g.point_other _ hi']
      constructor <;> linarith [hw i hi,(T.width_half i).1,(T.width_half i).2,
        (U.width_half i).1,(U.width_half i).2]
  refine ⟨v,move_sub,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine h.interior_P (hsub (move_sub ⟨x,hx.2,rfl⟩)) ?_
  have h₁ := (B.mem x).mp hx.1 _ h.mem
  have h₂ : ⟪h.normal,g.point U.mid⟫ = 1 := by rw [hn,g.point_inner]
  change ⟪h.normal,v+x⟫ < 1
  unfold v
  rw [inner_add_right,inner_add_right,inner_sub_right,h.point_inner,h₂,
    real_inner_smul_right,inner_dir]
  linarith

end RieszBases.Construction.Subdivision.Tile.Graph
