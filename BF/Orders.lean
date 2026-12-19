import BF.Core

/-! Read a consecutive window on C starting at `i`. The positions on D
are given by `e`; neither reflection nor a choice of origin on D is built in. -/
namespace BF
abbrev Port := ℕ × Bool
abbrev Profile := ℕ → ℕ → ℕ

def forward (t : ℕ) : Bool := t % 2 == 1

def unitAt (t : ℕ) (s : Bool) : Bool := t == (if s then 1 else 4)

def encode (n d : ℕ) : ℕ :=
  if d = 0 then 0 else if d = 1 then 1 else if d+1 = n then 4 else 2+d%2

variable {n : ℕ} [NeZero n] (e : Equiv.Perm (Fin n)) (i : Fin n)

def profile : Profile := fun x y => encode n (e (i+Fin.ofNat n y) - e (i+Fin.ofNat n x)).val

def hop (s : Bool) (x : Fin n) : Fin n := if s then x+1 else x-1

def rank (p : Port) : ℕ := (e.symm (hop p.2 (e (i+Fin.ofNat n p.1))) - i).val

/-- The progress condition forced by overlapping windows. -/
def Progress (g : Profile) (q : Port → ℕ) : Prop :=
  let s := forward (g 0 1)
  forward (g 1 2) = s ∧ 4 ≤ q (0,s) ∧ q (0,s) < q (3,!s) ∧ q (3,!s) < q (2,s)

/-- Rebase C at `i` and D at `e i`, choosing direction `s` on D. -/
def orient (s : Bool) : Equiv.Perm (Fin n) where
  toFun x := if s then e (i+x) - e i else e i - e (i+x)
  invFun y := e.symm (if s then e i + y else e i - y) - i
  left_inv x := by cases s <;> simp [add_sub_cancel, add_sub_cancel_left, sub_sub_cancel]
  right_inv y := by cases s <;> simp [add_sub_cancel, sub_sub_cancel, add_comm]

end BF
