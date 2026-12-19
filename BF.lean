import BF.Completion
import BF.Graph
import BF.Selection
import BF.Realize

/-!
# Berge–Fulkerson covers of cycle-permutation graphs

For each n ≥ 3 and every permutation e of Fin n, join position i of C to
position e(i) of D. The two rims and these spokes are the entire graph.
The cover predicate is the one from Formal Conjectures, stated for
Mathlib subgraphs of this graph.
-/
namespace BF

/-- On odd rims, the first two matchings each use a single spoke and their
spoke names differ by one of the four specified forward distances on C. -/
theorem oddCover {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) (e : Equiv.Perm (Fin n)) :
    ∃ M : Fin 6 → (cyclePermutation e).Subgraph,
      BergeFulkersonConjecture.IsPerfectMatchingCover (cyclePermutation e) 6 2 M ∧
      ∃ i d : Fin n, d.val ∈ [1,3,5,7] ∧ ∀ x,
        ((M 0).Adj (false, x) (true, e x) ↔ x = i) ∧
        ((M 1).Adj (false, x) (true, e x) ↔ x = i + d) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨i,d,hd,hs,pass⟩ := shortTrial hn ho e
  obtain ⟨a,hf,ha,ht⟩ := realize hn ho e i d hd hs pass
  obtain ⟨M, hM, u, v, hv, pair⟩ := completePair hn e i _ a hf (ha.symm ▸ hs) 10 ht
  obtain ⟨N, hN, spoke⟩ := hM.toSubgraphs e hn
  exact ⟨N, hN, u, v, hv, fun x =>
    ⟨(spoke 0 x).trans (pair x).1, (spoke 1 x).trans (pair x).2⟩⟩

/-- Every cycle-permutation graph admits a Berge–Fulkerson cover. -/
theorem bergeFulkerson {n : ℕ} (hn : 3 ≤ n) (e : Equiv.Perm (Fin n)) :
    ∃ M : Fin 6 → (cyclePermutation e).Subgraph,
      BergeFulkersonConjecture.IsPerfectMatchingCover (cyclePermutation e) 6 2 M := by
  let _ : NeZero n := ⟨by omega⟩
  by_cases he : n % 2 = 0
  · obtain ⟨rim,sp,hr,hs,hv⟩ := evenCover hn he e
    obtain ⟨M, hM, _⟩ := (double_of_labels e rim sp hr hs hv).toSubgraphs e hn
    exact ⟨M, hM⟩
  · obtain ⟨M,hM,_⟩ := oddCover hn (by omega) e
    exact ⟨M,hM⟩

/-- The cover is independent of the choice of vertex names. -/
theorem bergeFulkerson_of_iso {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    {e : Equiv.Perm (Fin n)} (f : G ≃g cyclePermutation e) :
    ∃ M : Fin 6 → G.Subgraph, BergeFulkersonConjecture.IsPerfectMatchingCover G 6 2 M := by
  classical
  obtain ⟨M, hM⟩ := bergeFulkerson hn e
  let N := fun j => (M j).comap f.toHom
  have adj (j : Fin 6) (v w : V) : (N j).Adj v w ↔ (M j).Adj (f v) (f w) :=
    ⟨And.right, fun h => ⟨f.map_rel_iff.mp ((M j).adj_sub h), h⟩⟩
  refine ⟨N, ?_, ?_⟩
  · intro j
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨w, hw, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp (hM.1 j) (f v)
    refine ⟨f.symm w, (adj j _ _).mpr ?_, fun z hz => f.injective ?_⟩
    · simpa using hw
    · simpa using hu _ ((adj j _ _).mp hz)
  · intro z hz
    induction z using Sym2.inductionOn with
    | _ v w =>
      refine Eq.trans ?_ (hM.2 s(f v, f w) (f.map_rel_iff.mpr hz))
      exact congrArg Finset.card (Finset.filter_congr fun j _ => adj j v w)

end BF
