module

public import RieszBases.Sufficiency.GraphRun.Column

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.GraphRun

open Criterion Relations Cuts Subdivision

variable {d n N K : ℕ} {a b c δ ε η r L : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {T : Tile d}

/-! The denominator, the input brick and the radius of a ball retained
after all columns are fixed before the final choice of the lattice. -/

theorem small_cube (hr : 0 < r) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, cube0 d L ⊆ Metric.ball 0 r := by
  have he := eventually_near (x := (0 : Space d)) (p := fun z => z ∈ Metric.ball 0 r)
    (Metric.ball_mem_nhds _ hr)
  exact he.mono fun L h x hx => h _ (cube0_iff_near.mp hx)

theorem one (C : Centers B η) (g : T.RationalGraph B)
    (hm : Disjoint (interior T.carrier) (interior (-T.carrier)))
    (ha : 0 < a) (hr : 0 < r) (hb : 0 < b) :
    ∃ (A : Brick d), A.carrier ⊆ Metric.ball 0 r ∧
    ∃ r' > 0, ∃ m : ℕ, 0 < m ∧ ∀ᶠ N : ℕ in atTop, m ∣ N →
      ∃ (V : Set (Space d)) (u : Space d), Metric.ball 0 r' ⊆ V ∧ V ⊆ cube0 d b ∧
        ∀ δ ε : ℝ, ∀ K : ℕ, Run C a δ ε K N A.carrier V T.carrier 0 0
          (T.cost P N - tcharge N u V) := by
  obtain ⟨l,hl,hmargin⟩ := g.margin
  have he : ∀ᶠ L : ℝ in 𝓝[>] 0, L ≤ b ∧ 2*L ≤ l ∧ 2*L ≤ min (4*η) (5*a) := by
    have hu : 0 < min b (min (l/2) (min (2*η) (2*a))) := by have := C.pos; positivity
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with L hL
    simp only [lt_min_iff] at hL
    exact ⟨by linarith,by linarith,le_min (by linarith) (by linarith)⟩
  obtain ⟨L,hs,⟨hb',hl',hL⟩,hp⟩ := ((small_cube (d := d) hr).and
    (he.and self_mem_nhdsWithin)).exists
  obtain ⟨F⟩ := frame g (L := L) hp fun x hx => by
    have hm := hmargin x hx
    constructor <;> linarith
  obtain ⟨r',hr',hball⟩ := F.contains
  have hq (i j k) (hk : k ≠ g.k) :
      ∃ q : ℚ, F.p j k - F.p i k - T.delta k = q := by
    rw [Frame.p,Frame.p,g.point_other _ hk,g.point_other _ hk]
    exact F.arith i j k hk
  obtain ⟨m,hmp,hmul⟩ := translations g.toGraph F.len F.p F.inner hq
  refine ⟨F.A,F.small.trans hs,r',hr',m,hmp,?_⟩
  filter_upwards [hmul,eventually_gt_atTop 0] with N hmul' hn hdiv
  obtain ⟨t,ht,hd⟩ := hmul' hdiv
  exact ⟨_,F.after t F.last,hball F.last _ (ht _),
    fun _ hx i => (F.small (F.sub_A _ hx) i).trans hb',
    fun _ _ _ => F.run hn hm hL t ht hd⟩

theorem cheap (hd : 3 ≤ d) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ((2*d : ℕ) : ℝ) * b^(d-1) ≤ c := by
  have he : Continuous (fun b : ℝ => ((2*d : ℕ) : ℝ) * b^(d-1)) := by fun_prop
  have ht := he.continuousWithinAt (x := 0) (s := Ioi 0)
  rw [ContinuousWithinAt,zero_pow (show d-1 ≠ 0 by omega),mul_zero] at ht
  obtain ⟨b,hb,hb'⟩ := ((ht.eventually (gt_mem_nhds hc)).and self_mem_nhdsWithin).exists
  exact ⟨b,hb',le_of_lt hb⟩

end RieszBases.Construction.GraphRun
