import Mathlib

/-! Incidence conventions for the two rims, their residual paths and the chord test. -/
namespace BF

abbrev Bit := ZMod 2
abbrev Colour := Bit × Bit
abbrev Duo := Finset Colour

/-- The order on endpoints is needed only for testing strict interlacement. -/
def between (a b x : ℕ) : Bool := (a < x && x < b) || (b < x && x < a)

def cross (s t : ℕ × ℕ) : Bool := between s.1 s.2 t.1 != between s.1 s.2 t.2

/-- An invertible cross-block between two halves of the marked chords. -/
def passes : List (ℕ × ℕ) → Bool
  | [] => true
  | [a,b] => cross a b
  | [a,b,c,d] =>
    let x := cross a b && cross c d
    let y := cross a c && cross b d
    let z := cross a d && cross b c
    (x != y) || (y != z)
  | _ => false

/-- In characteristic two the local alternating form is the determinant. -/
def det (p q : Colour) : Bit := p.1 * q.2 + p.2 * q.1

/-- Algebraic form of the four-colour extension lemma. -/
def Extension : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I]
    (T : (I → Bit) →ₗ[Bit] (I → Bit)) (A B : Finset I),
    Disjoint A B → A.card = B.card → A.card ≤ 2 →
    (∀ x y, ∑ i, (x i * T y i + y i * T x i) = 0) →
    (∀ x, (∀ i, i ∉ B → x i = 0) → (∀ i ∈ A, T x i = 0) → x = 0) →
    ∃ x y : I → Bit, ∀ i, (x i, y i) ≠ (0,0) ∧
      det (x i, y i) (T x i, T y i) = if i ∈ A ∪ B then 1 else 0

/-- Every path is represented once, with its two ends identified by `mate`.
The marked representatives are specified by their corner ends. -/
def TourLemma : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
    (key : V → ℕ) (mate : V → V) (marked : V → Bool) (cs : List V),
    Function.Injective key → Function.Involutive mate → (∀ v, mate v ≠ v) →
    cs.Nodup → (∀ v ∈ cs, mate v ∉ cs) →
    (∀ v, marked v = true ↔ v ∈ cs ∨ mate v ∈ cs) →
    passes (cs.map fun v => (key v, key (mate v))) = true →
    ∃ incoming outgoing : V → Colour,
      (∀ v, incoming v ≠ outgoing v) ∧
      (∀ v, {incoming (mate v), outgoing (mate v)} =
        if marked v then ({incoming v, outgoing v} : Duo)ᶜ else ({incoming v, outgoing v} : Duo)) ∧
      (∀ v w, key v < key w → (∀ z, key v < key z → key z < key w → False) →
        outgoing v = incoming w) ∧
      (∀ v w, (∀ z, key z ≤ key v) → (∀ z, key w ≤ key z) → outgoing v = incoming w)

/-- Row slots are indexed by *position* on that row, in the odd-arc direction. -/
abbrev Slot (n : ℕ) := Bool × Fin n

structure Arcs (n : ℕ) where
  f : Equiv.Perm (Fin n)
  d : Fin n
  zero : ∀ i, i.val = 0 → (f i).val = 0
  oddC : d.val % 2 = 1
  oddD : (f d).val % 2 = 1
  oddN : n % 2 = 1

namespace Arcs
variable {n : ℕ} (a : Arcs n)

def len (r : Bool) : ℕ := if r then (a.f a.d).val else a.d.val

def corner (v : Slot n) : Bool := v.2.val == 0 || v.2.val == a.len v.1

def onTour (v : Slot n) : Prop := v.2.val = 0 ∨ a.len v.1 ≤ v.2.val

instance (v : Slot n) : Decidable (a.onTour v) := by unfold onTour; infer_instance

abbrev Visit := {v : Slot n // a.onTour v}

def spoke (v : Slot n) : Slot n := if v.1 then (false, a.f.symm v.2) else (true, a.f v.2)

def step (v : Slot n) : Slot n :=
  let i := v.2.val
  let j := if i % 2 = 0 then i+1 else i-1
  if h : j < n then (v.1, ⟨j,h⟩) else v

def key (v : Slot n) : ℕ :=
  let i := v.2.val
  if v.1 then (if i = 0 then 3*n else 2*n+i-a.len true)
  else (if i = 0 then 0 else if i = a.len false then n else n-i)

def corners : List (Slot n) :=
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt a.d.isLt⟩
  [(false,z), (false,a.d), (true,a.f a.d), (true,z)]

/-- Bounded tracing is sufficient for a positive certificate: `none` is a timeout,
not an assertion that the path is unmarked. -/
def trace : ℕ → Slot n → Option (Slot n)
  | 0, _ => none
  | fuel+1, v =>
    let w := step v
    if a.corner w then some w else
    let u := a.spoke w
    if a.len u.1 < u.2.val then some u else trace fuel u

def test (fuel : ℕ) : Bool :=
  let ends := a.corners.map fun v => (v, a.trace fuel v)
  ends.all (fun e => e.2.isSome) && passes (ends.filterMap fun e => do
    let u ← e.2
    if a.corner u then none else some (a.key e.1, a.key u))

/-- The second pair on each vertex of the tour is the pair on the incident residual edge.
At an interior vertex the row pair and spoke pair are complementary. -/
def Filled : Prop := ∃ (inc out : a.Visit → Colour) (row sp : Slot n → Duo),
    (∀ v, inc v ≠ out v) ∧
    (∀ v w : a.Visit, a.key v < a.key w →
      (∀ z : a.Visit, a.key v < a.key z → a.key z < a.key w → False) → out v = inc w) ∧
    (∀ v w : a.Visit, (∀ z : a.Visit, a.key z ≤ a.key v) →
      (∀ z : a.Visit, a.key w ≤ a.key z) → out v = inc w) ∧
    (∀ v : a.Visit, (if a.corner v then row v else sp v) = ({inc v, out v} : Duo)ᶜ) ∧
    (∀ v, ¬ a.onTour v → row v = (sp v)ᶜ) ∧
    (∀ v : Slot n, v.2.val ≤ a.len v.1 → row v = row (step v) ∧ (row v).card = 2) ∧
    (∀ v, a.corner v = false → sp v = sp (a.spoke v) ∧ (sp v).card = 2)

end Arcs

/-- `rim r i` is the edge from i to i+1. The spoke named i meets row D at e i.
Exactly two of the six slots belong to each edge, and each slot chooses exactly
one incident edge at every vertex. -/
def Cover {n : ℕ} [NeZero n] (e : Equiv.Perm (Fin n)) : Prop :=
  ∃ (rim : Bool → Fin n → Finset (Fin 6)) (sp : Fin n → Finset (Fin 6)),
    (∀ r i, (rim r i).card = 2) ∧ (∀ i, (sp i).card = 2) ∧
    ∀ (r : Bool) (i : Fin n) (j : Fin 6),
      let x := if r then e i else i
      (if j ∈ rim r (x-1) then 1 else 0) + (if j ∈ rim r x then 1 else 0) +
        (if j ∈ sp i then 1 else 0) = (1 : ℕ)

end BF
