module

public import RieszBases.Sufficiency.Criterion.Match

@[expose] public section

/-!
# Resolving and reassembling the physical function

On a fixed pair of lattice subsets the resolver is a fixed matrix.
Only finitely many such pairs occur. This proves square integrability
of the solution using just finite sums, indicators and translations.
-/
open Set MeasureTheory Filter
open scoped ENNReal ComplexConjugate

noncomputable section
namespace RieszBases.Criterion

theorem mem_pieces {Y I : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (p : Y → I) (s : Set I) (hs : s.Finite) (hm : ∀ i, MeasurableSet {y | p y = i})
    (hp : ∀ᵐ y ∂μ, p y ∈ s) (f : I → Y → ℂ) (hf : ∀ i, MemLp (f i) 2 μ) :
    MemLp (fun y => f (p y) y) 2 μ := by
  classical
  have hh (i : I) := (hf i).indicator (hm i).nullMeasurableSet
  refine (memLp_finsetSum hs.toFinset (fun i _ => hh i)).ae_eq ?_
  filter_upwards [hp] with y hy
  simp [Set.indicator,hy]

variable {d N J : ℕ} {P A Z : Set (Space d)}

theorem measurable_fibre_eq (hS : MeasurableSet P) (t : Set (Index d)) :
    MeasurableSet {y | fibre N P y = t} := by
  have e : {y | fibre N P y = t} = ⋂ n, {y | n ∈ fibre N P y ↔ n ∈ t} := by
    ext; simp only [Set.mem_ofPred,Set.ext_iff,Set.mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  by_cases hn : n ∈ t
  · simp only [hn, iff_true]; exact measurable_fibre hS n
  · simp only [hn, iff_false]; exact (measurable_fibre hS n).compl

theorem mem_probe {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f : Y → Index d → ℂ) (hf : ∀ i, MemLp (fun y => f y i) 2 μ) (p : Poly d) :
    MemLp (fun y => probe (f y) p) 2 μ := by
  simp_rw [probe_eq]
  exact memLp_finsetSum _ fun i _ => (hf i).const_mul _

namespace Stage
variable (M : Stage N P A Z J)

def decode (y : Space d) := M.patch.resolver (fibre N P y) (fibre N A y)

theorem decode_spec (y : Space d) :
    M.patch.Solves (fibre N P y) (fibre N A y) (M.decode y) :=
  M.patch.resolver_spec M.sub y (fibre_finite M.pos M.compact.isBounded y)
    (fibre_finite M.pos M.bounded y)

def solution (g : M.G) (y : Space d) (n : Index d) :=
  Patch.solveAt (M.decode y) (M.original g y) (M.shifted g y) n

include M in
theorem measurable_A : MeasurableSet A := by
  exact M.adm.start ▸ M.adm.measurable 0

theorem solution_mem (g : M.G) (n : Index d) :
    MemLp (fun y => M.solution g y n) 2 (baseMeasure N d) := by
  let p := fun y => (fibre N P y,fibre N A y)
  let s := (⋃ y ∈ cube N d, fibre N P y).powerset ×ˢ (⋃ y ∈ cube N d, fibre N A y).powerset
  have hs : s.Finite := (fibres_finite M.pos M.compact.isBounded).powerset.prod
    (fibres_finite M.pos M.bounded).powerset
  have hm (i) : MeasurableSet {y | p y = i} := by
    have e : {y | p y = i} = {y | fibre N P y = i.1} ∩ {y | fibre N A y = i.2} := by
      ext; simp [p,Prod.ext_iff]
    rw [e]
    exact (measurable_fibre_eq M.compact.isClosed.measurableSet _).inter
      (measurable_fibre_eq M.measurable_A _)
  have hp : ∀ᵐ y ∂baseMeasure N d, p y ∈ s := by
    filter_upwards [ae_restrict_mem (μ := volume) measurable_cube] with y hy
    exact ⟨fun _ h => Set.mem_iUnion₂.mpr ⟨y,hy,h⟩,fun _ h => Set.mem_iUnion₂.mpr ⟨y,hy,h⟩⟩
  let f := fun i : Set (Index d) × Set (Index d) => fun y =>
    Patch.solveAt (M.patch.resolver i.1 i.2) (M.original g y) (M.shifted g y) n
  apply mem_pieces p s hs hm hp f
  intro i
  have ho (m : Index d) : MemLp (fun y => M.original g y m) 2 (baseMeasure N d) :=
    (M.mem_read g (.inl m)).restrict _
  have hb (s : Bool) (m : Index d) :
      MemLp (fun y => M.shifted g y s m) 2 (baseMeasure N d) :=
    (mem_shift (M.mem_along g s) (scaled N m)).restrict _
  exact (mem_probe _ ho _).add ((mem_probe _ (hb true) _).add (mem_probe _ (hb false) _))

def rebuild (g : M.G) (x : Space d) := M.solution g (reduce N x) (address N x)

theorem rebuild_mem (g : M.G) : MemLp (M.rebuild g) 2 (volume.restrict P) := by
  let s := ⋃ y ∈ cube N d, fibre N P y
  have hm (n : Index d) : MeasurableSet {x : Space d | address N x = n} := by
    have ha : Measurable (address (d := d) N) := by unfold address; fun_prop
    exact ha (measurableSet_singleton n)
  have hp : ∀ᵐ x ∂volume.restrict P, address N x ∈ s := by
    filter_upwards [ae_restrict_mem (μ := volume) M.compact.isClosed.measurableSet] with x hx
    refine Set.mem_iUnion₂.mpr ⟨reduce N x,reduce_mem M.pos _,?_⟩
    change reduce N x + scaled N (address N x) ∈ P
    rwa [restore]
  let f := fun n x => (cube N d).indicator (fun y => M.solution g y n) (x + -scaled N n)
  have h (n : Index d) : MemLp (f n) 2 (volume.restrict P) := by
    have hv := (memLp_indicator_iff_restrict measurable_cube.nullMeasurableSet).mpr
      (M.solution_mem g n)
    exact (mem_shift hv _).restrict _
  refine (mem_pieces (address N) s (fibres_finite M.pos M.compact.isBounded) hm hp f h).ae_eq ?_
  exact Eventually.of_forall fun x => by
    change (cube N d).indicator _ (x + -scaled N (address N x)) = _
    rw [← sub_eq_add_neg]
    exact Set.indicator_of_mem (reduce_mem M.pos x) _


theorem reconstruct (f : Physical P) :
    f =ᵐ[volume.restrict P] M.rebuild (M.back f) := by
  rw [EventuallyEq,ae_restrict_iff' M.compact.isClosed.measurableSet]
  filter_upwards [ae_add_countable (fun n => -scaled N n) (M.equations_back f)] with x h hx
  let y := reduce N x
  let n := address N x
  have he : y + scaled N n = x := restore _ _
  have hn : n ∈ fibre N P y := by change y + scaled N n ∈ P; rwa [he]
  have hv := h n
  rw [← sub_eq_add_neg] at hv
  have hh := (M.decode_spec y).unique (hv (reduce_mem M.pos _)) n hn
  change f (y + scaled N n) = M.solution (M.back f) y n at hh
  rw [he] at hh
  exact hh

theorem back_injective : Function.Injective M.back := by
  intro f g h
  have h₁ := M.reconstruct f
  rw [h] at h₁
  exact Lp.ext (h₁.trans (M.reconstruct g).symm)

theorem back_surjective : Function.Surjective M.back := by
  intro g
  let f := (M.rebuild_mem g).toLp (M.rebuild g)
  have he : ∀ᵐ x ∂volume, x ∈ P → f x = M.rebuild g x :=
    (ae_restrict_iff' M.compact.isClosed.measurableSet).mp (M.rebuild_mem g).coeFn_toLp
  refine ⟨f,M.eq_back_of_equations ?_⟩
  filter_upwards [ae_add_countable (scaled (d := d) N) he] with y hy hcy
  have h (n : Index d) (hn : n ∈ fibre N P y) :
      f (y + scaled N n) = M.solution g y n := by
    rw [hy _ hn,rebuild,reduce_add M.pos hcy,address_add M.pos hcy]
  have hs := (M.decode_spec y).matches (M.original g y) (M.shifted g y)
  constructor
  · intro n hn
    exact (h n (M.patch.select_subset _ hn)).trans (hs.1 n hn)
  · intro s n hn
    have hh : Relations.Supported (fibre N P y) (M.patch.generator s * atom n) := by
      cases s
      · exact Patch.supported_mul _ M.patch.supportQ (atom_mem hn)
      · exact Patch.supported_mul _ M.patch.supportP (atom_mem hn)
    exact (Patch.probe_ext h hh).trans (hs.2 s n hn)

/-- The adjoint of the physical kernel-coordinate map. -/
def physicalEquiv : Physical P ≃L[ℂ] M.G :=
  ContinuousLinearEquiv.ofBijective M.back
    (LinearMap.ker_eq_bot.mpr M.back_injective)
    (LinearMap.range_eq_top.mpr M.back_surjective)

end Stage
end RieszBases.Criterion
