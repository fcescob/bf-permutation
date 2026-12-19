import BF.Completion
import BF.Selection
import BF.Realize

/-!
# Berge–Fulkerson covers of cycle-permutation graphs

For each n ≥ 3 and every permutation e of Fin n, join position i of C to
position e(i) of D. The two rims and these spokes are the entire graph.
`DoubleCover` asks for six sets of edges, each incident exactly once at
every vertex, covering every edge in exactly two distinct slots.
-/
namespace BF

/-- On odd rims, the first two matchings each use a single spoke and their
spoke names differ by one of the four specified forward distances on C. -/
theorem oddCover {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ho : n % 2 = 1)
    (e : Equiv.Perm (Fin n)) : ∃ M, DoubleCover e M ∧ ShortPair M := by
  obtain ⟨i,d,hd,hs,pass⟩ := shortTrial hn ho e
  obtain ⟨a,hf,ha,ht⟩ := realize hn ho e i d hd hs pass
  exact completePair hn e i _ a hf (ha.symm ▸ hs) 10 ht

/-- Every cycle-permutation graph admits a Berge–Fulkerson cover. -/
theorem bergeFulkerson {n : ℕ} [NeZero n] (hn : 3 ≤ n) (e : Equiv.Perm (Fin n)) :
    ∃ M : Fin 6 → Set (Edge n), DoubleCover e M := by
  by_cases he : n % 2 = 0
  · obtain ⟨rim,sp,hr,hs,hv⟩ := evenCover hn he e
    exact ⟨_, double_of_labels e rim sp hr hs hv⟩
  · obtain ⟨M,hM,_⟩ := oddCover hn (by omega) e
    exact ⟨M,hM⟩

end BF
