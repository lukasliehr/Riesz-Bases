module

public import RieszBases.Sufficiency.Cuts.Frame

@[expose] public section

/-!
# Allocating the finitely many signed sites

Each orientation has five roles. The first is used for writing, the
second for resets, and the third for flattening the upper profile.
The fourth is for the final coordinate trims and the fifth is reserved
for the last discard.
-/
open Set MeasureTheory Filter Topology

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {d : ℕ} {a η : ℝ} {P : Set (Space d)} {B : Normal P} {C : Centers B η}

abbrev Role := Fin 5

structure Bank (C : Centers B η) (a : ℝ) where
  port : ∀ f : Frame d, Role → Site C a f
  unique : ∀ {f g : Frame d} {u v : Role} {s t : Bool} {z : Space d},
    (port f u).atSite (signed s z) → (port g v).atSite (signed t z) →
    f = g ∧ u = v ∧ s = t

namespace Bank

private theorem abs_signed (s : Bool) (x : ℝ) : |signed s x| = |x| := by
  cases s <;> simp [signed]

private theorem near_signed {x y : Space d} (s : Bool) :
    Near a x (signed s y) ↔ Near a (signed s x) y := by
  cases s
  · exact ⟨fun h => by simpa [signed] using h.neg,fun h => by simpa [signed] using h.neg⟩
  · rfl

theorem exists_bank (hd : 3 ≤ d) (C : Centers B η) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Nonempty (Bank C a) := by
  classical
  have he (f : Frame d) : ∃ k : Fin d, k ≠ f.axis := by
    by_cases h : f.axis.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp [h] at this⟩
    · exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e.symm)⟩
  choose k hk using he
  let e := Fintype.equivFin (Frame d × Role)
  let M := Fintype.card (Frame d × Role)
  have hc : 0 < η / (12*M + 5 : ℝ) := by have := C.pos; positivity
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hc).filter_mono nhdsWithin_le_nhds] with a ha hu
  have ha : 0 < a := ha
  have hu : a * (12*M + 5 : ℝ) < η := (lt_div_iff₀ (by positivity)).mp hu
  let dist := fun f u => 12 * a * (e (f,u)).val
  let loc := fun f u => C.c (Frame.axis f) + dist f u • Relations.dir (k f)
  have hc (f u i) :
      loc f u i = C.c f.axis i + (if i = k f then dist f u else 0) := by
    simp [loc,Relations.dir]
  have hf (f u) : loc f u f.axis = 1 := by
    rw [hc,ite_eq_right (hk f).symm,add_zero,C.onFace]
  have hpos (f u) : 0 ≤ dist f u := by unfold dist; positivity
  have hub (f u) : dist f u ≤ 12 * a * M :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (e (f,u)).isLt.le) (by positivity)
  have hn (f u) : Near (12 * a * M) (loc f u) (C.c f.axis) := by
    intro i
    rw [hc,add_sub_cancel_left]
    split
    · rw [abs_of_nonneg (hpos _ _)]; exact hub _ _
    · rw [abs_zero]; positivity
  have hbase (f u x) (h : Near (5*a) x (loc f u)) : Near η x (C.c f.axis) :=
    (h.trans (hn f u)).mono (by linarith)
  let port : ∀ f : Frame d, Role → Site C a f := fun f u =>
    { center := signed f.sign (loc f u)
      face := by rw [Frame.proj,signed_coord]; exact (signed_involutive _ _).trans (hf _ _)
      zone := by
        intro x h
        have h' := (near_signed _).mp h
        exact ⟨hbase _ _ _ h',by
          have := (abs_le.mp (h' f.axis)).2
          rw [hf] at this
          linarith⟩ }
  refine ⟨⟨port,?_⟩⟩
  intro f g u v s t z hp hq
  let x := signed f.sign (signed s z)
  let y := signed g.sign (signed t z)
  have hx : Near (5*a) x (loc f u) := (near_signed _).mp hp
  have hy : Near (5*a) y (loc g v) := (near_signed _).mp hq
  have hxy : x = y ∨ x = -y := by
    unfold x y
    cases f.sign <;> cases g.sign <;> cases s <;> cases t <;> simp [signed]
  have h₁ := hbase _ _ _ hx
  have h₂ := hbase _ _ _ hy
  have hax : f.axis = g.axis := by
    by_contra he
    have hl := (abs_le.mp (h₁ f.axis)).1
    have hh := abs_le.mp (h₂ f.axis)
    rw [C.onFace] at hl
    have hm := abs_le.mp (C.margin g.axis f.axis he)
    rcases hxy with e | e <;> rw [e] at hl <;> simp only [PiLp.neg_apply] at * <;>
      linarith [C.pos]
  have eq : x = y := by
    rcases hxy with h | h
    · exact h
    have hl := (abs_le.mp (h₁ f.axis)).1
    have hh := (abs_le.mp (h₂ g.axis)).1
    rw [C.onFace,h,hax,PiLp.neg_apply] at hl
    rw [C.onFace] at hh
    linarith [C.small]
  rw [← eq] at hy
  have hd := hx.symm.trans hy
  have hle (f g : Frame d) (u v : Role) (he : f.axis = g.axis)
      (hd : Near (5*a + 5*a) (loc f u) (loc g v)) : (e (f,u)).val ≤ (e (g,v)).val := by
    have hh := (abs_le.mp (hd (k f))).2
    rw [hc,hc,he,ite_eq_left rfl] at hh
    have h₃ : dist f u ≤ 5*a + 5*a + dist g v := by split at hh <;> linarith [hpos g v]
    by_contra! h
    have hh' : ((e (g,v)).val : ℝ) + 1 ≤ (e (f,u)).val := by exact_mod_cast h
    unfold dist at h₃
    nlinarith
  have hv := e.injective (Fin.ext (le_antisymm (hle f g u v hax hd) (hle g f v u hax.symm hd.symm)))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
  refine ⟨rfl,rfl,?_⟩
  by_contra h
  have hneg : signed t z = -signed s z := by
    cases s <;> cases t <;> simp [signed] at h ⊢
  exact (port f u).separate hp (hneg ▸ hq)

end Bank
end RieszBases.Cuts
