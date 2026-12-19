import BF.Orders

/-! Simulate the corner test using only pair types on the interval [0,d]
and comparisons of the C-positions of D-neighbours. Direction `true` is the
original direction on D. A timeout is a failed test, not a missing mark. -/
namespace BF

inductive End where
  | corner (id : ℕ)
  | C (p : Port)
  | D (x : ℕ)
  deriving DecidableEq, Repr, Inhabited, BEq

def dOdd (g : Profile) (s : Bool) (x y : ℕ) : Bool :=
  x != y && (forward (g x y) == s)

def dLess (g : Profile) (s : Bool) (x y : ℕ) : Bool :=
  x != y && ((dOdd g s 0 x != dOdd g s x y) == dOdd g s 0 y)

def nextD (g : Profile) (d : ℕ) (p : Port) : Option ℕ :=
  (List.range (d+1)).find? fun y => unitAt (g p.1 y) p.2

def traceSym (g : Profile) (d : ℕ) (s : Bool) : ℕ → Bool → ℕ → Option (Option End)
  | 0, _, _ => none
  | fuel+1, false, x =>
    let y := if x % 2 = 0 then x+1 else x-1
    if y == 0 || y == d then some none else
    if dLess g s d y then some (some (.D y)) else traceSym g d s fuel true y
  | fuel+1, true, x =>
    let p : Port := (x, s != dOdd g s 0 x)
    match nextD g d p with
    | none => some (some (.C p))
    | some y => if y == 0 || y == d then some none else traceSym g d s fuel false y

def marks (g : Profile) (d : ℕ) : Option (List (End × End)) := do
  let s := forward (g 0 d)
  let ends ← [(false,0), (false,d), (true,d), (true,0)].mapM
    (fun p => traceSym g d s 10 p.1 p.2)
  return ends.zipIdx.filterMap fun (m,j) => m.map fun x => (.corner j, x)

def region : End → ℕ
  | .corner j => 2*j
  | .C _ => 1
  | .D _ => 5

def earlier (g : Profile) (s : Bool) (lt : Port → Port → Bool) (a b : End) : Bool :=
  match a, b with
  | .C p, .C q => lt q p
  | .D x, .D y => dLess g s x y
  | _, _ => region a < region b

def crosses {α : Type} (lt : α → α → Bool) (a b : α × α) : Bool :=
  let inside := fun x => (lt a.1 x && lt x a.2) || (lt a.2 x && lt x a.1)
  inside b.1 != inside b.2

def wins {α : Type} (lt : α → α → Bool) : List (α × α) → Bool
  | [] => true
  | [a,b] => crosses lt a b
  | [a,b,c,d] =>
    let x := crosses lt a b && crosses lt c d
    let y := crosses lt a c && crosses lt b d
    let z := crosses lt a d && crosses lt b c
    (x != y) || (y != z)
  | _ => false

def trial (g : Profile) (d : ℕ) (lt : Port → Port → Bool) : Bool :=
  match marks g d with
  | none => false
  | some ms => wins (earlier g (forward (g 0 d)) lt) ms

/-- Avoidance of all the short-pair tests. -/
def Avoids {n : ℕ} [NeZero n] (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : Fin n) (d : ℕ), d < n → d ∈ [1,3,5,7] →
    trial (profile e i) d (fun p q => decide (rank e i p < rank e i q)) = false

end BF
