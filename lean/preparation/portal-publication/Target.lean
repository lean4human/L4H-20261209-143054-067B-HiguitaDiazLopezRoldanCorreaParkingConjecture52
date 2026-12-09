import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-- Boolean membership in the closed neighborhood of the vertex v. -/
private def parking52Closed (V : Type*) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Bool :=
  decide (v = w) || decide (G.Adj v w)

/-- The available vertices after parking at v and removing its closed neighborhood. -/
def parking52After (V : Type*) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) : Finset V :=
  s.filter (fun w => !parking52Closed V G v w)

/-- Probability of parking at most k more vertices in the sequential model. -/
def parking52Seq (V : Type*) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Nat → Finset V → ℚ
  | 0, s => if s = ∅ then 1 else 0
  | k + 1, s =>
    if s = ∅ then 1 else
      (∑ v ∈ s, parking52Seq V G k (parking52After V G s v)) / (s.card : ℚ)

/-- Maximal independent sets are the terminal configurations. -/
def parking52Jammed (V : Type*) (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal G.IsIndepSet (s : Set V)

private theorem parking52JammedIff (V : Type*) (G : SimpleGraph V) (s : Finset V) :
    parking52Jammed V G s ↔
      (∀ v ∈ s, ∀ w ∈ s, ¬G.Adj v w) ∧
      (∀ w : V, ∃ v ∈ s, v = w ∨ G.Adj v w) := by
  unfold parking52Jammed
  rw [Set.maximal_iff_forall_insert (fun {a b} h hb => h.mono hb)]
  constructor
  · rintro ⟨hi, extend⟩
    refine ⟨fun v hv w hw ha => hi hv hw ha.ne ha, fun w => ?_⟩
    by_cases hw : w ∈ s
    · exact ⟨w, hw, Or.inl rfl⟩
    · by_contra! hmiss
      apply extend w hw
      rw [← SimpleGraph.isClique_compl, SimpleGraph.isClique_insert_of_notMem hw]
      refine ⟨(SimpleGraph.isClique_compl G).2 hi, fun v hv => ?_⟩
      exact ⟨fun eq => hw (eq.symm ▸ hv), fun ha => (hmiss v hv).2 ha.symm⟩
  · rintro ⟨hi, hd⟩
    refine ⟨fun {_} hv {_} hw _ => hi _ hv _ hw, fun w hw ht => ?_⟩
    obtain ⟨v, hv, he | ha⟩ := hd w
    · exact hw (he ▸ hv)
    · exact ht (Set.mem_insert_of_mem _ hv) (Set.mem_insert _ _) ha.ne ha

private def parking52JammedDecidable (V : Type*) [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : Decidable (parking52Jammed V G s) :=
  decidable_of_iff _ (parking52JammedIff V G s).symm

/-- The fraction of all terminal configurations with size at most k. -/
def parking52Static (V : Type*) [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) : ℚ :=
  letI : DecidablePred (parking52Jammed V G) := parking52JammedDecidable V G
  let m := (Finset.univ : Finset V).powerset.filter (parking52Jammed V G)
  ((m.filter fun s => s.card ≤ k).card : ℚ) / (m.card : ℚ)

/-- Higuita-Diaz, López and Roldán-Correa, Conjecture 5.2. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 3 → ∀ k : Nat, parking52Seq V G k Finset.univ ≤ parking52Static V G k
