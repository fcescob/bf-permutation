import BF.Parity
import BF.Chord
import BF.Paths
import BF.Lift
import BF.Global
import BF.Matchings

namespace BF

/-- A passing trace gives an actual cover in the *original* coordinates.
The two retained slots are witnessed in the same list of six matchings. -/
theorem completePair {n : ℕ} [NeZero n] (hn : 3 ≤ n) (e : Equiv.Perm (Fin n))
    (i : Fin n) (s : Bool) (a : Arcs n) (hf : a.f = orient e i s)
    (hd : a.d.val ∈ [1,3,5,7]) (fuel : ℕ) (ht : a.test fuel = true) :
    ∃ M, DoubleCover e M ∧ ShortPair M := by
  have filled := Arcs.fill (tourLemma extension) a fuel ht
  obtain ⟨rim,sp,single,hr,hs,hv⟩ := a.singleSpokeCover hn filled
  rw [hf] at hv
  obtain ⟨rim',hr',hs',hv'⟩ := unorientSpokes e i s sp rim ⟨hr,hs,hv⟩
  refine ⟨matching rim' (fun x => sp (x-i)), double_of_labels e _ _ hr' hs' hv', i, a.d, hd, ?_⟩
  intro x
  change (0 ∈ sp (x-i) ↔ x = i) ∧ (1 ∈ sp (x-i) ↔ x = i + a.d)
  rw [(single (x-i)).1, (single (x-i)).2, sub_eq_zero, sub_eq_iff_eq_add, add_comm a.d i]
  simp

end BF
