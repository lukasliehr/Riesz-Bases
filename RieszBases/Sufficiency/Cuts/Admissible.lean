module

public import RieszBases.Sufficiency.Cuts.Ready

@[expose] public section

/-!
# Admissibility after preparing the test sites
-/
open Set MeasureTheory Filter Module

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d J K : ℕ} {a b η : ℝ} {P A Z : Set (Space d)}
    {B : Normal P} {C : Centers B η} {S : State d} {L : Plan d J}
    {Q : Fin J → Finset (Index d)} {t : Space d}

theorem Ready.realized (ha : 0 ≤ a) (hb : b ≤ a) (h : L.Valid C a b)
    (hr : Reach C a S) (hs : S.U = cube0 d b)
    (hw : Ready C a N L S Q t)
    (H : Patch N P (cube0 d a) (C.enlarged a)) : L.Realized H := by
  let R := L.extended Q t
  refine hr.realized ha ⟨J+1,R,?_,fun f hf => L.ext_cost Q t h f hf⟩
  refine ⟨(L.ext_start Q t h).trans hs.symm,by simp [R,Plan.extended],L.ext_nested Q t h,
    L.ext_measurable Q t h,?_,?_⟩
  · intro j
    have hh := ae_lattice N h.separate
    filter_upwards [ae_restrict_of_ae hh] with y hy
    refine Script.independent R H S (hr.inside ha).1 y
      (hw.private_tests ha h hb hr y hy) ?_ j
    rintro ⟨⟨k,s,m⟩,hp⟩ l hl
    rcases Ready.use h hb y k s m hp l hl with hz | hz
    · exact (hw.hit _ _ _ _ hz).1
    · exact hz.2.2
  · intro j
    refine Eventually.of_forall ?_
    rintro y ⟨s,m⟩ hi
    cases j using Fin.lastCases
    · simp [R,Plan.extended,show (Fin.last J).succ = Fin.last (J+1) from rfl] at hi
    · rename_i i
      have hh : signed s (y + scaled N m) - L.t i ∈ L.U i.succ := by
        simpa only [R,Steps.undo,Plan.ext_t,← Fin.castSucc_succ,Plan.ext_U] using hi
      rw [h.update,sub_add_cancel] at hh
      apply Submodule.mem_sup_left
      refine Submodule.sum_mem _ fun l hl => mono_mem H ?_
      apply (mem_signed hr.symmetric s _).mp
      change signed s (y + scaled N (Script.index (s,m) l)) ∈ _
      rw [Ready.signed_at]
      change l ∈ (L.extended Q t).Λ i.castSucc at hl
      rw [Plan.ext_Λ,Plan.mem_testList] at hl
      rcases hl with hq | ⟨hc,rfl⟩
      · exact (hw.test i _ hh.2.1.1).mp hh.2.1 _ hq
      · rw [Criterion.scaled_zero,add_zero]
        exact .inl (hh.2.2 hc)

end RieszBases.Cuts
