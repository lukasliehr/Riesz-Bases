module

public import RieszBases.Sufficiency.Criterion.Sections
public import RieszBases.Sufficiency.Criterion.Dual

@[expose] public section

/-!
# The physical coordinate map

An original row reads a translate of the function. An added row reads
a finite linear combination of translates, using the conjugated
coefficients of the corresponding kernel generator.
-/
open Set MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section
namespace RieszBases.Criterion

variable {d N J : ℕ} {P A Z : Set (Space d)}

abbrev Physical (P : Set (Space d)) := Lp ℂ 2 (volume.restrict P)

namespace Stage
variable (M : Stage N P A Z J)

def offset : Row d J → Space d
  | .inl n => scaled N n
  | .inr (j,s,m) => scaled N m - signed s (M.steps.t j)

def terms : Row d J → Poly d
  | .inl _ => atom 0
  | .inr (_,s,_) => M.patch.generator s

theorem point_undo (y : Space d) (j : Fin J) (s : Bool) (m : Index d) :
    y + M.offset (.inr (j,s,m)) = signed s (M.steps.undo N j y (s,m)) := by
  cases s <;> simp [Steps.undo,offset,signed] <;> abel

theorem support_active {r : Row d J} {y : Space d} (hr : r ∈ M.steps.active M.patch y)
    (n : Index d) (hn : n ∈ (M.terms r).coeff.support) :
    y + (M.offset r + scaled N n) ∈ P := by
  rw [← add_assoc]
  rcases r with m | ⟨j,s,m⟩
  · have : n = 0 := by simpa [terms,atom] using hn
    rw [this,scaled_zero,add_zero]
    exact M.patch.select_subset _ hr
  · have ha : M.steps.undo N j y (s,m) ∈ A := M.layer_sub j hr
    rw [point_undo]
    have hs := (M.signed_mem s).mpr ha
    cases s
    · exact M.patch.supportQ _ hn _ hs
    · exact M.patch.supportP _ hn _ hs

def transform (f : Space d → ℂ) (y : Space d) (r : Row d J) :=
  ∑ n ∈ (M.terms r).coeff.support,
    conj ((M.terms r).coeff n) * f (y + (M.offset r + scaled N n))

theorem transform_base (f : Space d → ℂ) (y : Space d) (m : Index d) :
    M.transform f y (.inl m) = f (y + scaled N m) := by
  simp [transform,terms,atom,offset]

theorem transform_kernel (f : Space d → ℂ) (y : Space d) (m : Index d)
    (j : Fin J) (s : Bool) (z : Space d) (l : Index d)
    (he : z + scaled N l = M.move j s (y + scaled N m)) :
    M.transform f z (.inr (j,s,l)) =
      probe (fun n => f (y + scaled N n)) (M.patch.generator s * atom m) := by
  have hp : z + M.offset (.inr (j,s,l)) = y + scaled N m := by
    rw [point_undo,M.undo_move _ _ _ _ _ he,signed_involutive]
  rw [probe_mul]
  unfold transform
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← add_assoc,hp,scaled_add,add_assoc]
  rfl

theorem transform_mem (f : Physical P) :
    MemLp (fun z : Space d × M.allRows => M.transform f z.1 z.2.val) 2 M.modelMeasure := by
  have h0 := (memLp_indicator_iff_restrict M.compact.isClosed.measurableSet.nullMeasurableSet).mpr
    (Lp.memLp f)
  let F := fun z : Space d × M.allRows => M.transform (P.indicator f) z.1 z.2.val
  have hmem : MemLp F 2 ((baseMeasure N d).prod Measure.count) := by
    apply mem_count_prod
    intro r
    change MemLp (fun y => M.transform (P.indicator f) y r.val) 2 (baseMeasure N d)
    unfold transform
    refine memLp_finsetSum (M.terms r.val).coeff.support fun n _ => ?_
    exact ((mem_shift h0 (M.offset r.val + scaled N n)).const_mul _).restrict _
  refine (hmem.restrict M.region).ae_eq ?_
  apply M.ae_model_iff.mpr
  filter_upwards with y hy r hr
  change M.transform (P.indicator f) y r.val = M.transform f y r.val
  unfold transform
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Set.indicator_of_mem (M.support_active hr n hn)]

def backFun (f : Physical P) : M.G := (M.transform_mem f).toLp _

theorem backFun_apply (f : Physical P) : ∀ᵐ y ∂volume,
    y ∈ cube N d → ∀ r : M.allRows, r.val ∈ M.steps.active M.patch y →
      M.backFun f (y,r) = M.transform f y r.val :=
  M.ae_model_iff.mp (M.transform_mem f).coeFn_toLp

theorem transfer_ae {p : Space d → Prop} (hp : ∀ᵐ x ∂volume.restrict P, p x) :
    ∀ᵐ y ∂volume, ∀ r ∈ M.steps.active M.patch y,
      ∀ n ∈ (M.terms r).coeff.support, p (y + (M.offset r + scaled N n)) := by
  have hh := (ae_restrict_iff' M.compact.isClosed.measurableSet).mp hp
  filter_upwards [ae_add_countable (fun q : Row d J × Index d =>
    M.offset q.1 + scaled N q.2) hh] with y hy r hr n hn
  exact hy (r,n) (M.support_active hr n hn)


def backLinear : Physical P →ₗ[ℂ] M.G where
  toFun := M.backFun
  map_add' := by
    intro f g
    apply Lp.ext
    apply M.ae_model_iff.mpr
    filter_upwards [M.backFun_apply (f+g),M.backFun_apply f,M.backFun_apply g,
      M.ae_model_iff.mp (Lp.coeFn_add (M.backFun f) (M.backFun g)),
      M.transfer_ae (Lp.coeFn_add f g)] with y h h₁ h₂ h₃ h₄ hy r hr
    rw [h hy r hr,h₃ hy r hr,Pi.add_apply,h₁ hy r hr,h₂ hy r hr]
    unfold transform
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [h₄ _ hr n hn,Pi.add_apply,mul_add]
  map_smul' := by
    intro c f
    change M.backFun (c • f) = c • M.backFun f
    apply Lp.ext
    apply M.ae_model_iff.mpr
    filter_upwards [M.backFun_apply (c • f),M.backFun_apply f,
      M.ae_model_iff.mp (Lp.coeFn_smul c (M.backFun f)),
      M.transfer_ae (Lp.coeFn_smul c f)] with y h h₁ h₂ h₃ hy r hr
    rw [h hy r hr,h₂ hy r hr,Pi.smul_apply,h₁ hy r hr,smul_eq_mul]
    unfold transform
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [h₃ _ hr n hn,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem back_closed (u : ℕ → Physical P) (x : Physical P) (z : M.G)
    (hu : Tendsto u atTop (𝓝 x)) (hz : Tendsto (M.backLinear ∘ u) atTop (𝓝 z)) :
    z = M.backLinear x := by
  obtain ⟨a,ha,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨b,hb,hbe⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hz.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  apply Lp.ext
  apply M.ae_model_iff.mpr
  filter_upwards [M.backFun_apply x,ae_all_iff.mpr (fun k => M.backFun_apply (u k)),
    M.transfer_ae hae,M.ae_model_iff.mp hbe] with y hx hu' h h' hy r hr
  rw [show M.backLinear x = M.backFun x from rfl,hx hy r hr]
  apply tendsto_nhds_unique (h' hy r hr)
  change Tendsto (fun n => M.backFun (u (a (b n))) (y,r)) atTop _
  simp_rw [fun k => hu' k hy r hr]
  exact tendsto_finsetSum _ (fun n hn =>
    tendsto_const_nhds.mul ((h _ hr n hn).comp hb.tendsto_atTop))

def back : Physical P →L[ℂ] M.G := ContinuousLinearMap.ofSeqClosedGraph (M.back_closed)

theorem back_apply (f : Physical P) : ∀ᵐ y ∂volume,
    y ∈ cube N d → ∀ r : M.allRows, r.val ∈ M.steps.active M.patch y →
      M.back f (y,r) = M.transform f y r.val := M.backFun_apply f

end Stage
end RieszBases.Criterion
