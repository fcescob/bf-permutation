import BF.Geometry

namespace BF.Cert

/-! Each row of the strict upper triangle occupies 30 bits. Within a row,
the nearest pair is in the low three bits. -/

private def upper (c x y : ℕ) : ℕ :=
  (c >>> (3 * (10*x + (y-x-1)))) &&& 7

def unpack (c : ℕ) : Profile := fun x y =>
  if x < y then upper c x y else if y < x then revTag (upper c y x) else 0

-- Keep the fixed shift folded when generating equations on symbolic codes.
private def pushRow (r : ℕ) : ℕ := r <<< 30

private theorem pushRow_eq (r : ℕ) : pushRow r = r <<< 30 := rfl

/-- Keep the first row of the prefix, extend it by one tag, and take all
remaining rows from the suffix. -/
def join (k l r t : ℕ) : ℕ :=
  (l % 1073741824) + (t <<< (3*(k-1))) + pushRow r

variable {n : ℕ} [NeZero n] (e : Equiv.Perm (Fin n)) (i : Fin n)

private def row : ℕ → ℕ
  | 0 => 0
  | d+1 => row d + (profile e i 0 (d+1) <<< (3*d))

def code (e : Equiv.Perm (Fin n)) (i : Fin n) : ℕ → ℕ
  | 0 => 0
  | d+1 => row e i d + pushRow (code e (i+1) d)

private theorem tag_lt (y : ℕ) : profile e i 0 y < 8 := by
  unfold profile encode
  split_ifs <;> omega

private theorem row_lt (d : ℕ) : row e i d < 2 ^ (3*d) := by
  induction d with
  | zero => simp [row]
  | succ d ih =>
    rw [row, Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add]
    have ht := Nat.mul_le_mul_right (2 ^ (3*d))
      (show profile e i 0 (d+1) ≤ 7 from Nat.le_of_lt_succ (tag_lt e i _))
    omega

private theorem row_fit {d : ℕ} (hd : d ≤ 10) : row e i d < 2 ^ 30 :=
  (row_lt e i d).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem code_two : code e i 2 = profile e i 0 1 := by
  simp [code, row, pushRow_eq]

theorem code_join (k : ℕ) (hk : 2 ≤ k) (hb : k ≤ 10) :
    join k (code e i k) (code e (i+1) k) (profile e i 0 k) = code e i (k+1) := by
  cases k with
  | zero => omega
  | succ d =>
    have head : code e i (d+1) % 1073741824 = row e i d := by
      rw [code, pushRow_eq, Nat.shiftLeft_eq, show 1073741824 = 2 ^ 30 by decide,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (row_fit e i (by omega))]
    rw [join, head, Nat.succ_sub_one, code.eq_2 e i (d+1), row.eq_2 e i d]

private theorem high (a b w : ℕ) (ha : a < 2 ^ w) : (a + (b <<< w)) >>> w = b := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem low (a b d w : ℕ) (hd : d+3 ≤ w) :
    ((a + (b <<< w)) >>> d) &&& 7 = (a >>> d) &&& 7 := by
  change ((a + (b <<< w)) >>> d) &&& (2^3-1) = (a >>> d) &&& (2^3-1)
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    ← Nat.mod_mul_right_div_self, ← Nat.pow_add]
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hd), Nat.add_mul_mod_self_right,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hd)]

private theorem row_get {d j : ℕ} (hj : j < d) :
    (row e i d >>> (3*j)) &&& 7 = profile e i 0 (j+1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [row]
    by_cases h : j = d
    · subst j
      rw [high _ _ _ (row_lt e i d)]
      change profile e i 0 (d+1) &&& (2^3-1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (tag_lt e i _)]
    · rw [low _ _ _ _ (by omega)]
      exact ih (by omega)

private theorem profile_step (x y : ℕ) :
    profile e (i+1) x y = profile e i (x+1) (y+1) := by
  have shift (a : ℕ) : Fin.ofNat n (a+1) = 1 + Fin.ofNat n a := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Fin.val_ofNat, Fin.val_ofNat, ← Nat.add_mod, Nat.add_comm]
  simp only [profile, shift, add_assoc]

private theorem upper_code {k x y : ℕ} (hxy : x < y) (hy : y < k) (hb : k ≤ 11) :
    upper (code e i k) x y = profile e i x y := by
  induction k generalizing i x y with
  | zero => omega
  | succ k ih =>
    cases y with
    | zero => omega
    | succ y =>
      cases x with
      | zero =>
        rw [code, pushRow_eq, upper, show 3*(10*0 + (y+1-0-1)) = 3*y by omega,
          low _ _ _ _ (by omega)]
        exact row_get e i (by omega)
      | succ x =>
        rw [code, pushRow_eq, upper,
          show 3*(10*(x+1) + (y+1-(x+1)-1)) = 30 + 3*(10*x + (y-x-1)) by omega,
          Nat.shiftRight_add, high _ _ _ (row_fit e i (by omega))]
        exact (ih (i+1) (x := x) (y := y) (by omega) (by omega) (by omega)).trans
          (profile_step e i x y)

theorem unpack_code (hn : 5 ≤ n) (ho : n % 2 = 1) (e : Equiv.Perm (Fin n))
    (ha : Avoids e) (i : Fin n) (k : ℕ) (hk : k ≤ n) (hb : k ≤ 11) :
    Agree k (unpack (code e i k)) (profile e i) := by
  have hs := (geometry hn ho e ha i k hk (profile e i) (fun _ _ _ _ => rfl)).1
  intro x y hx hy
  unfold unpack
  split
  · exact upper_code e i (by assumption) hy hb
  split
  · rename_i h
    rw [upper_code e i h hx hb, (hs.tags y x h hx).2]
  · have : x = y := by omega
    subst y
    exact (hs.diag x hx).symm

end BF.Cert
