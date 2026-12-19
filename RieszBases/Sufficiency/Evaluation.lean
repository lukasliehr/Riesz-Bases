module

public import Mathlib

@[expose] public section

/-!
# Simultaneous evaluation in Proposition 4.2, Step 1

At each stage pick a single nonzero vector in every kernel which is still
nontrivial. A point outside the union of their zero sets decreases all the
remaining dimensions. This avoids determinants on products of manifolds.
-/

open Set Module

namespace RieszBases.Evaluation

variable {X ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
  (ev : ∀ i, X → V i →ₗ[ℂ] ℂ)

omit [∀ i, FiniteDimensional ℂ (V i)] in
/-- Evaluation on the first n points. -/
def sample (s : ℕ → X) (n : ℕ) (i : ι) : V i →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun k => ev i (s k)

omit [∀ i, FiniteDimensional ℂ (V i)] in
theorem mem_ker (s : ℕ → X) (n : ℕ) (i : ι) (x : V i) :
    x ∈ LinearMap.ker (sample ev s n i) ↔ ∀ k < n, ev i (s k) x = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  exact ⟨fun h k hk => h ⟨k,hk⟩, fun h k => h k k.isLt⟩

variable [TopologicalSpace X] [BaireSpace X] [Nonempty X] [Countable ι]

/-- Simultaneous evaluation for spaces in which a nonzero vector has an
open dense set of nonzero evaluations. Only a common dimension bound is
needed, so the index type can even be countable. -/
theorem exists_samples (hsep : ∀ i (x : V i), x ≠ 0 →
    IsOpen {p | ev i p x ≠ 0} ∧ Dense {p | ev i p x ≠ 0})
    (N : ℕ) (hN : ∀ i, finrank ℂ (V i) ≤ N) :
    ∃ s : ℕ → X, ∀ i, Function.Bijective (sample ev s (finrank ℂ (V i)) i) := by
  classical
  have aux (m : ℕ) : ∃ s : ℕ → X, ∀ n ≤ m, ∀ i,
      finrank ℂ (LinearMap.ker (sample ev s n i)) ≤ finrank ℂ (V i) - n := by
    induction m with
    | zero =>
      obtain ⟨p⟩ := ‹Nonempty X›
      refine ⟨fun _ => p, fun n hn i => ?_⟩
      rw [Nat.eq_zero_of_le_zero hn, Nat.sub_zero]
      exact Submodule.finrank_le _
    | succ m ih =>
      obtain ⟨s, hs⟩ := ih
      let K := fun i => LinearMap.ker (sample ev s m i)
      have good (i : ι) : ∃ U : Set X, IsOpen U ∧ Dense U ∧
          ∀ p ∈ U, K i ≠ ⊥ → ∃ x ∈ K i, ev i p x ≠ 0 := by
        by_cases h : K i = ⊥
        · exact ⟨univ, isOpen_univ, dense_univ, fun _ _ h' => (h' h).elim⟩
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
        exact ⟨_, (hsep i x hx0).1, (hsep i x hx0).2, fun _ hp _ => ⟨x, hx, hp⟩⟩
      choose U ho hd hu using good
      obtain ⟨p, hp⟩ := (dense_iInter_of_isOpen ho hd).nonempty
      let t := Function.update s m p
      have ht (k : ℕ) (hk : k < m) : t k = s k := Function.update_of_ne hk.ne _ _
      refine ⟨t, fun n hn i => ?_⟩
      rcases lt_or_eq_of_le hn with h | rfl
      · have he : sample ev t n i = sample ev s n i := by
          ext x j
          change ev i (t j) x = ev i (s j) x
          rw [ht j (by omega)]
        rw [he]
        exact hs n (by omega) i
      · let L := LinearMap.ker (sample ev t (m+1) i)
        have hle : L ≤ K i := by
          intro x hx
          apply (mem_ker ev s m i x).mpr
          intro k hk
          rw [← ht k hk]
          exact (mem_ker ev t (m+1) i x).mp hx k (by omega)
        by_cases h0 : K i = ⊥
        · have hl : L = ⊥ := le_bot_iff.mp (hle.trans_eq h0)
          rw [Submodule.finrank_eq_zero.mpr hl]
          exact Nat.zero_le _
        obtain ⟨x, hx, hxp⟩ := hu i p (mem_iInter.mp hp i) h0
        have hlt : L < K i := lt_of_le_not_ge hle fun hge => by
          have h := (mem_ker ev t (m+1) i x).mp (hge hx) m (Nat.lt_succ_self _)
          exact hxp (by simpa [t] using h)
        have hdrop := Submodule.finrank_lt_finrank_of_lt hlt
        have hbound : finrank ℂ (K i) ≤ finrank ℂ (V i) - m := hs m le_rfl i
        change finrank ℂ L ≤ _
        omega
  obtain ⟨s, hs⟩ := aux N
  refine ⟨s, fun i => ?_⟩
  have h := hs _ (hN i) i
  rw [Nat.sub_self] at h
  have hinj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_pi, Fintype.card_fin])).mp hinj⟩

end RieszBases.Evaluation
