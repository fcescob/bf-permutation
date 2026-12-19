import BF.Matchings
import BF.Official

/-! From the named edges used in the construction to Mathlib subgraphs. -/
namespace BF

open SimpleGraph

variable {n : ℕ} (e : Equiv.Perm (Fin n))

/-- Two copies of `cycleGraph n`, joined by the matching `i ↦ e i`.
The Boolean is the row (`false` for C, `true` for D); the second coordinate
is the position on that row, not the name of the incident spoke. -/
def cyclePermutation : SimpleGraph (Bool × Fin n) where
  Adj
    | (false, i), (false, j) | (true, i), (true, j) => (cycleGraph n).Adj i j
    | (false, i), (true, j) | (true, j), (false, i) => e i = j
  symm.symm := by
    rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ h <;> first | exact h | exact (cycleGraph n).adj_symm h
  loopless.irrefl := by
    rintro ⟨_ | _, i⟩ <;> exact (cycleGraph n).irrefl

variable [NeZero n] (hn : 3 ≤ n)

private def endpoints : Edge n → Sym2 (Bool × Fin n)
  | .rim r i => s((r, i), (r, i + 1))
  | .spoke i => s((false, i), (true, e i))

include hn in
private theorem rim_adj (r : Bool) (i j : Fin n) :
    (cyclePermutation e).Adj (r, i) (r, j) ↔ i = j + 1 ∨ j = i + 1 := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [← sub_eq_iff_eq_add', ← sub_eq_iff_eq_add']
  cases r <;> simp only [cyclePermutation, cycleGraph_adj', Fin.ext_iff, h1]

include hn in
private theorem endpoints_mem (a : Edge n) : endpoints e a ∈ (cyclePermutation e).edgeSet := by
  cases a with
  | rim r i => exact (rim_adj e hn r i (i + 1)).mpr (.inr rfl)
  | spoke i => exact (rfl : e i = e i)

include hn in
private theorem exists_endpoints (z : Sym2 (Bool × Fin n)) (hz : z ∈ (cyclePermutation e).edgeSet) :
    ∃ a, endpoints e a = z := by
  induction z using Sym2.inductionOn with
  | _ u v =>
    rcases u with ⟨r, i⟩
    rcases v with ⟨t, j⟩
    by_cases h : r = t
    · subst t
      rcases (rim_adj e hn r i j).mp hz with rfl | rfl
      · exact ⟨.rim r j, Sym2.eq_swap⟩
      · exact ⟨.rim r i, rfl⟩
    cases r <;> cases t <;> try contradiction
    · change e i = j at hz
      subst j
      exact ⟨.spoke i, rfl⟩
    · change e j = i at hz
      subst i
      exact ⟨.spoke j, Sym2.eq_swap⟩

-- A reversal cannot give a second name for the same rim edge: that would
-- mean that advancing two positions returns to the starting vertex.
include hn in
private theorem endpoints_injective : Function.Injective (endpoints e) := by
  have h2 : (1 : Fin n) + 1 ≠ 0 := by
    rw [Ne, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega),
      Nat.mod_eq_of_lt (by omega), Fin.val_zero]
    decide
  intro a b h
  cases a <;> cases b <;> simp only [endpoints, Sym2.eq_iff, Prod.mk.injEq] at h
  · rcases h with ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _, he⟩
    · rfl
    · exact (h2 (by simpa [add_assoc] using he)).elim
  all_goals grind

private theorem incident_iff (r : Bool) (i : Fin n) (a : Edge n) :
    Incident e r i a ↔ (r, if r then e i else i) ∈ endpoints e a := by
  cases r <;> cases a <;> simp [Incident, endpoints, eq_sub_iff_add_eq] <;> grind

private def edgeSubgraph (m : Set (Edge n)) : (cyclePermutation e).Subgraph where
  verts := Set.univ
  Adj u v := s(u, v) ∈ endpoints e '' m
  adj_sub := by
    rintro u v ⟨a, _, ha⟩
    rw [← SimpleGraph.mem_edgeSet, ← ha]
    exact endpoints_mem e hn a
  edge_vert _ := Set.mem_univ _
  symm.symm u v := by rw [Sym2.eq_swap]; exact id

private theorem perfect_edgeSubgraph {m : Set (Edge n)} (hm : PerfectMatching e m) :
    (edgeSubgraph e hn m).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  rintro ⟨r, i⟩
  have h : ∃! a, (r, i) ∈ endpoints e a ∧ a ∈ m := by
    simp_rw [PerfectMatching, incident_iff] at hm
    cases r
    · exact hm false i
    · simpa using hm true (e.symm i)
  obtain ⟨a, ⟨ha, ham⟩, hu⟩ := h
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp ha
  refine ⟨w, ⟨a, ham, hw⟩, ?_⟩
  rintro z ⟨b, hb, hz⟩
  have hba := hu b ⟨Sym2.mem_iff_exists.mpr ⟨z, hz⟩, hb⟩
  subst b
  exact Sym2.congr_right.mp (hz.symm.trans hw)

include hn in
/-- Realize the six slots as subgraphs, preserving every spoke in each slot. -/
theorem DoubleCover.toSubgraphs {M : Fin 6 → Set (Edge n)} (hM : DoubleCover e M) :
    ∃ N : Fin 6 → (cyclePermutation e).Subgraph,
      BergeFulkersonConjecture.IsPerfectMatchingCover (cyclePermutation e) 6 2 N ∧
      ∀ j x, (N j).Adj (false, x) (true, e x) ↔ Edge.spoke x ∈ M j := by
  classical
  have mem (a : Edge n) (j : Fin 6) :
      endpoints e a ∈ (edgeSubgraph e hn (M j)).edgeSet ↔ a ∈ M j := by
    have he : (edgeSubgraph e hn (M j)).edgeSet = endpoints e '' M j := by
      ext z
      induction z using Sym2.inductionOn
      rfl
    rw [he, (endpoints_injective e hn).mem_set_image]
  refine ⟨fun j => edgeSubgraph e hn (M j), ⟨fun j => perfect_edgeSubgraph e hn (hM.1 j), ?_⟩,
    fun j x => mem (.spoke x) j⟩
  intro z hz
  obtain ⟨a, rfl⟩ := exists_endpoints e hn z hz
  obtain ⟨j, k, hjk, h⟩ := hM.2 a
  refine Finset.card_eq_two.mpr ⟨j, k, hjk, ?_⟩
  ext l
  simp [mem, h]

end BF
