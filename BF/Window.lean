import BF.Trial

namespace BF

/-- `around g x y z` means D encounters y before z when starting at x. -/
def around (g : Profile) (x y z : ℕ) : Bool :=
  y != z && ((forward (g x y) != forward (g y z)) == forward (g x z))

def revTag : ℕ → ℕ
  | 1 => 4
  | 2 => 3
  | 3 => 2
  | 4 => 1
  | _ => 0

/-- A pair of different ports can name the same vertex only across a gap of length two. -/
def tieOK (k : ℕ) (g : Profile) (p q : Port) : Bool :=
  p == q || (p.2 != q.2 &&
    let x := if p.2 then p.1 else q.1
    let y := if p.2 then q.1 else p.1
    g x y == 2 && (List.range k).all fun z => z == x || z == y || !around g x z y)

def interval (g : Profile) (a : ℕ) : Profile := fun x y => g (a+x) (a+y)

def rebased (q : Port → ℕ) (a : ℕ) (p : Port) := q (a+p.1, p.2)

def rotLT (q : Port → ℕ) (a : ℕ) (p r : Port) : Bool :=
  let x := rebased q a p
  let y := rebased q a r
  if decide (x < a) == decide (y < a) then decide (x < y) else decide (a ≤ x)

/-- Information available to the exterior-order calculation on `k` consecutive names. -/
structure Local (k : ℕ) (g : Profile) (q : Port → ℕ) : Prop where
  known : ∀ p : Port, p.1 < k → ∀ y, y < k → (q p = y ↔ unitAt (g p.1 y) p.2 = true)
  tie : ∀ p r : Port, p.1 < k → r.1 < k → k ≤ q p → q p = q r → tieOK k g p r = true
  fails : ∀ a d : ℕ, a+d < k → d ∈ [1,3,5,7] → trial (interval g a) d (rotLT q a) = false

def Agree (k : ℕ) (g h : Profile) : Prop := ∀ x y, x < k → y < k → g x y = h x y

/-- Necessary conditions on the discrete pair types. -/
structure Shape (k : ℕ) (g : Profile) : Prop where
  diag : ∀ x, x < k → g x x = 0
  tags : ∀ x y, x < y → y < k → g x y ∈ [1,2,3,4] ∧ g y x = revTag (g x y)
  trans : ∀ x y z, x < k → y < k → z < k →
    around g 0 x y = true → around g 0 y z = true → around g 0 x z = true
  unit : ∀ x y z, x < k → y < k → z < k → x ≠ z →
    g x y = 1 → around g x z y = false

end BF
