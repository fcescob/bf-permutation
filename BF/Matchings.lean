import BF.Core

/-! The graph itself. Vertices are indexed by their row and spoke name.
On the second rim, name `i` occurs at position `e i`. Edges of a rim are
indexed by their starting position, with arithmetic in `Fin n`. -/
namespace BF

inductive Edge (n : ℕ) where
  | rim (row : Bool) (start : Fin n)
  | spoke (name : Fin n)
  deriving DecidableEq

variable {n : ℕ} [NeZero n] (e : Equiv.Perm (Fin n))

def Incident (row : Bool) (i : Fin n) (a : Edge n) : Prop :=
  let x := if row then e i else i
  a = .rim row (x-1) ∨ a = .rim row x ∨ a = .spoke i

def PerfectMatching (m : Set (Edge n)) : Prop :=
  ∀ row i, ∃! a, Incident e row i a ∧ a ∈ m

def DoubleCover (M : Fin 6 → Set (Edge n)) : Prop :=
  (∀ j, PerfectMatching e (M j)) ∧
  ∀ a, ∃ j k : Fin 6, j ≠ k ∧ ∀ l, a ∈ M l ↔ l = j ∨ l = k

/-- The extra conclusion on odd rims. `d.val` is the forward distance on C. -/
def ShortPair (M : Fin 6 → Set (Edge n)) : Prop :=
  ∃ i d : Fin n, d.val ∈ [1,3,5,7] ∧
    ∀ x, (Edge.spoke x ∈ M 0 ↔ x = i) ∧ (Edge.spoke x ∈ M 1 ↔ x = i+d)

def matching (rim : Bool → Fin n → Finset (Fin 6)) (sp : Fin n → Finset (Fin 6))
    (j : Fin 6) : Set (Edge n) :=
  {a | j ∈ match a with | .rim r x => rim r x | .spoke i => sp i}

private theorem unique_of_one {α : Type} (m : Set α) (a b c : α)
    [Decidable (a ∈ m)] [Decidable (b ∈ m)] [Decidable (c ∈ m)]
    (h : (if a ∈ m then 1 else 0) + (if b ∈ m then 1 else 0) +
      (if c ∈ m then 1 else 0) = (1 : ℕ)) :
    ∃! x, (x = a ∨ x = b ∨ x = c) ∧ x ∈ m := by
  split_ifs at h <;> try omega
  · refine ⟨a, ⟨.inl rfl, by assumption⟩, ?_⟩
    rintro x ⟨rfl | rfl | rfl, hx⟩ <;> first | rfl | contradiction
  · refine ⟨b, ⟨.inr (.inl rfl), by assumption⟩, ?_⟩
    rintro x ⟨rfl | rfl | rfl, hx⟩ <;> first | rfl | contradiction
  · refine ⟨c, ⟨.inr (.inr rfl), by assumption⟩, ?_⟩
    rintro x ⟨rfl | rfl | rfl, hx⟩ <;> first | rfl | contradiction

/-- Convert the local incidence equations into six sets of graph edges. -/
theorem double_of_labels (rim : Bool → Fin n → Finset (Fin 6)) (sp : Fin n → Finset (Fin 6))
    (hr : ∀ r i, (rim r i).card = 2) (hs : ∀ i, (sp i).card = 2)
    (hv : ∀ (r : Bool) (i : Fin n) (j : Fin 6),
      let x := if r then e i else i
      (if j ∈ rim r (x-1) then 1 else 0) + (if j ∈ rim r x then 1 else 0) +
        (if j ∈ sp i then 1 else 0) = (1 : ℕ)) : DoubleCover e (matching rim sp) := by
  constructor
  · intro j r i
    let x := if r then e i else i
    exact @unique_of_one _ (matching rim sp j) (.rim r (x-1)) (.rim r x) (.spoke i)
      (inferInstanceAs (Decidable (j ∈ rim r (x-1)))) (inferInstanceAs (Decidable (j ∈ rim r x)))
      (inferInstanceAs (Decidable (j ∈ sp i))) (hv r i j)
  · intro a
    let t := match a with | .rim r x => rim r x | .spoke i => sp i
    have ht : t.card = 2 := by cases a with
      | rim r x => exact hr r x
      | spoke i => exact hs i
    obtain ⟨j,k,hjk,he⟩ := Finset.card_eq_two.mp ht
    refine ⟨j,k,hjk,fun l => ?_⟩
    change l ∈ t ↔ _
    simp [he]

end BF
