import BF.Packing
import BF.Exterior

/-!
# Certificates for the overlapping-window induction

A window is an arrow between its two shorter windows. A row of a table
stores the packed profile, the two shorter row numbers, and a potential.
All possible extensions must either contradict a necessary condition,
increase the potential strictly, or appear in the next table at equal
potential. On a closed walk all potentials must be equal. This verifies
the sliding deletions without asking the kernel to find components.

The generator is untrusted. In particular we check the bounds of each
successor interval, the overlap, every possible missing pair type, and
that the surviving boards still have room to grow.
-/
namespace BF.Cert

structure Table where
  size : ℕ
  data : ℕ

namespace Table

-- A record has 330 profile bits, five 10-bit fields and one 4-bit witness.
def field (t : Table) (i start mask : ℕ) := (t.data >>> (384*i + start)) &&& mask
def board (t : Table) (i : ℕ) := t.field i 0 (2^330 - 1)
def src (t : Table) (i : ℕ) := t.field i 330 1023
def dst (t : Table) (i : ℕ) := t.field i 340 1023
def weight (t : Table) (i : ℕ) := t.field i 350 1023
def lo (t : Table) (i : ℕ) := t.field i 360 1023
def hi (t : Table) (i : ℕ) := t.field i 370 1023
def missing (t : Table) (i : ℕ) := t.field i 380 15

end Table

abbrev Initial (t : Table) : Prop := t.size = 2 ∧ t.board 0 = 2 ∧ t.board 1 = 3 ∧
  t.src 0 = 0 ∧ t.src 1 = 0 ∧ t.dst 0 = 0 ∧ t.dst 1 = 0

/-- The order at the first quadruple, in either direction on D. -/
def model (s : Bool) : Profile := fun x y =>
  if x = y then 0 else if ((decide (x < y) == ((x+y)%2 == 1)) == s) then 3 else 2

def firstFour (c : ℕ) : Bool :=
  let m := model (forward (unpack c 0 1))
  (List.range 4).all fun x => (List.range 4).all fun y => m x y == unpack c x y

abbrev Final (t : Table) : Prop :=
  (List.range t.size).all (fun i => firstFour (t.board i)) = true

def room (k : ℕ) (u : Table) (i : ℕ) : Bool :=
  let x := u.missing i
  x < k && (List.range k).all fun y => unpack (u.board i) x y != 1

/-- The next table is sorted by source as well. The two boundary tests
below certify that no matching suffix can fall outside [lo, hi). -/
def bounds (u : Table) (i : ℕ) : Bool :=
  (i+1 ≥ u.size || u.src i ≤ u.src (i+1)) &&
  (u.lo i == 0 || u.src (u.lo i - 1) < u.dst i) &&
  (u.hi i == u.size || u.dst i < u.src (u.hi i)) && u.lo i ≤ u.hi i && u.hi i ≤ u.size

def badUnit (k : ℕ) (g : Profile) (h : ℕ) : Bool :=
  let x := h % 16
  let y := (h >>> 4) % 16
  let z := (h >>> 8) % 16
  x < k && y < k && z < k && x != z && g x y == 1 && around g x z y

def badOrder (k : ℕ) (g : Profile) (h : ℕ) : Bool :=
  let x := h % 16
  let y := (h >>> 4) % 16
  let z := (h >>> 8) % 16
  x < k && y < k && z < k && around g 0 x y && around g 0 y z && !around g 0 x z

/-- A hint either points to a retained extension, proves strict increase,
or supplies a short contradiction (unit gap, order, or failed trials). -/
def checkMove (k : ℕ) (u v : Table) (i j tag h : ℕ) : Bool :=
  let c := join k (u.board i) (u.board j) tag
  let p := h >>> 3
  match h % 8 with
  | 0 => u.weight i == u.weight j && p < v.size && v.src p == i && v.dst p == j && v.board p == c
  | 1 => u.weight i < u.weight j
  | 2 => badUnit (k+1) (unpack c) p
  | 3 => badOrder (k+1) (unpack c) p
  | 4 => blocked (k+1) (unpack c) p
  | _ => false

def checkRow (k : ℕ) (u v : Table) (i hints : ℕ) : Bool :=
  bounds u i && room k u i &&
    (List.range (u.hi i - u.lo i)).all fun offset =>
      [1,2,3,4].all fun tag =>
        let h := (hints >>> (196*(4*offset+tag-1))) &&& (2^196 - 1)
        checkMove k u v i (u.lo i + offset) tag h

def Rows (k : ℕ) (u v : Table) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → ∃ h, checkRow k u v i h = true

abbrev Layer (k : ℕ) (u v : Table) := Rows k u v 0 u.size

/-- Break evaluation into small independent reductions. The bounds in the
conclusion, including the final endpoint, are checked rather than assumed. -/
def check (k : ℕ) (u v : Table) (b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => a == b
  | a, h::hs => checkRow k u v a h && check k u v b (a+1) hs

variable {k a b d : ℕ} {u v : Table}

theorem Rows.of_check (hs : List ℕ) (ht : check k u v b a hs = true) : Rows k u v a b := by
  induction hs generalizing a with
  | nil => simp only [check, beq_iff_eq] at ht; intro i hi hj; omega
  | cons h hs ih =>
    rw [check, Bool.and_eq_true] at ht
    intro i hi hj
    rcases hi.eq_or_lt with rfl | hl
    · exact ⟨h, ht.1⟩
    · exact ih ht.2 i hl hj

theorem Rows.append (x : Rows k u v a b) (y : Rows k u v b d) : Rows k u v a d := by
  intro i hi hj
  rcases lt_or_ge i b with h | h
  · exact x i hi h
  · exact y i h hj

private theorem Layer.valid (ok : Layer k u v) (i : ℕ) (hi : i < u.size) :
    bounds u i = true ∧ room k u i = true := by
  obtain ⟨h,hh⟩ := ok i (Nat.zero_le _) hi
  exact (Bool.and_eq_true_iff.mp hh).1 |> Bool.and_eq_true_iff.mp

private theorem Layer.sorted (ok : Layer k u v) {i j : ℕ} (le : i ≤ j) (hj : j < u.size) :
    u.src i ≤ u.src j := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h := (ok.valid j (by omega)).1
    simp only [bounds, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact le_trans (ih (by omega)) (h.1.1.1.1.resolve_left (by omega))

private theorem Layer.range (ok : Layer k u v) {i j : ℕ} (hi : i < u.size)
    (hj : j < u.size) (he : u.dst i = u.src j) : u.lo i ≤ j ∧ j < u.hi i := by
  have h := (ok.valid i hi).1
  simp only [bounds, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,hl⟩,hr⟩,h₁⟩,h₂⟩ := h
  constructor
  · by_contra! hlt
    have := ok.sorted (show j ≤ u.lo i - 1 by omega) (by omega)
    omega
  · by_contra! hle
    have := ok.sorted hle hj
    omega

private theorem move_sound {i j tag h : ℕ} {q : Port → ℕ}
    (ok : checkMove k u v i j tag h = true)
    (hs : Shape (k+1) (unpack (join k (u.board i) (u.board j) tag)))
    (hl : Local (k+1) (unpack (join k (u.board i) (u.board j) tag)) q) :
    u.weight i < u.weight j ∨
    (u.weight i = u.weight j ∧ ∃ p, p < v.size ∧ v.src p = i ∧ v.dst p = j ∧
      v.board p = join k (u.board i) (u.board j) tag) := by
  unfold checkMove at ok
  dsimp only at ok
  split at ok
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    exact .inr ⟨ok.1.1.1.1, _, ok.1.1.1.2, ok.1.1.2, ok.1.2, ok.2⟩
  · exact .inl (of_decide_eq_true ok)
  · simp only [badUnit, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,hne⟩,hu⟩,hc⟩ := ok
    rw [hs.unit _ _ _ hx hy hz hne hu] at hc
    contradiction
  · simp only [badOrder, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,h₁⟩,h₂⟩,h₃⟩ := ok
    rw [hs.trans _ _ _ hx hy hz h₁ h₂] at h₃
    contradiction
  · exact (blocked_sound hl ok).elim
  · contradiction

private theorem Layer.checked (ok : Layer k u v) {i j tag : ℕ} (hi : i < u.size)
    (hj : j < u.size) (he : u.dst i = u.src j) (ht : tag ∈ [1,2,3,4]) :
    ∃ h, checkMove k u v i j tag h = true := by
  obtain ⟨h,hh⟩ := ok i (Nat.zero_le _) hi
  obtain ⟨hl,hr⟩ := ok.range hi hj he
  have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).2 (j - u.lo i)
    (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a tag ht
  rw [Nat.add_sub_of_le hl] at b
  exact ⟨_, b⟩

variable {n : ℕ} [NeZero n] (e : Equiv.Perm (Fin n))

/-- The table contains the actual cyclic walk, with the overlap indices
witnessed simultaneously. No injectivity of the table is needed. -/
def Occurs (k : ℕ) (t : Table) := ∃ idx : Fin n → ℕ, ∀ i,
  idx i < t.size ∧ t.board (idx i) = code e i k ∧ t.dst (idx i) = t.src (idx (i+1))

theorem initial_sound (hn : 3 ≤ n) (ho : n % 2 = 1) (ha : Avoids e) (h : Initial u) :
    Occurs e 2 u := by
  obtain ⟨sz,b₀,b₁,s₀,s₁,d₀,d₁⟩ := h
  refine ⟨fun i => if profile e i 0 1 = 2 then 0 else 1, fun i => ?_⟩
  have htag := noUnit hn ho e ha i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at htag
  rw [code_two]
  dsimp only
  rcases htag with h | h <;> rw [h] <;> split_ifs <;> simp_all

private theorem cyclic_eq (f : Fin n → ℕ) (h : ∀ i, f i ≤ f (i+1)) (i : Fin n) :
    f i = f (i+1) := by
  have walk (j : Fin n) (m : ℕ) : f j ≤ f (j + Fin.ofNat n m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have add : Fin.ofNat n (m+1) = Fin.ofNat n m + 1 := by
        ext
        simp only [Fin.ofNat, Fin.val_add, Fin.val_one']
        rw [← Nat.add_mod]
      rw [add, ← add_assoc]
      exact ih.trans (h _)
  exact le_antisymm (h i) (by simpa using walk (i+1) (i - (i+1)).val)

variable (hn : 5 ≤ n) (ho : n % 2 = 1) (ha : Avoids e)
include hn ho ha

theorem advance (hk : 2 ≤ k) (hb : k ≤ 10) (ok : Layer k u v)
    (prev : k ≤ n ∧ Occurs e k u) : k+1 ≤ n ∧ Occurs e (k+1) v := by
  obtain ⟨hlen,idx,h⟩ := prev
  have long : k+1 ≤ n := by
    have hl := (geometry hn ho e ha 0 k hlen _ (unpack_code hn ho e ha 0 k hlen (by omega))).2
    have hr := (ok.valid _ (h 0).1).2
    simp only [room, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      bne_iff_ne, (h 0).2.1] at hr
    let p : Port := (u.missing (idx 0),true)
    have hp : rank e 0 p < n := Fin.isLt _
    by_contra! hle
    have hit := (hl.known p hr.1 _ (show rank e 0 p < k by omega)).mp rfl
    exact (hr.2 _ (by omega)) (beq_iff_eq.mp hit)
  have moves (i : Fin n) : u.weight (idx i) < u.weight (idx (i+1)) ∨
      (u.weight (idx i) = u.weight (idx (i+1)) ∧ ∃ p, p < v.size ∧ v.src p = idx i ∧
        v.dst p = idx (i+1) ∧ v.board p = code e i (k+1)) := by
    let tag := profile e i 0 k
    have hs := (geometry hn ho e ha i (k+1) long _ (fun _ _ _ _ => rfl)).1
    have ht : tag ∈ [1,2,3,4] := (hs.tags 0 k (by omega) (by omega)).1
    obtain ⟨hint,hintOk⟩ := ok.checked (h i).1 (h (i+1)).1 (h i).2.2 ht
    have eq : join k (u.board (idx i)) (u.board (idx (i+1))) tag = code e i (k+1) := by
      rw [(h i).2.1, (h (i+1)).2.1]; exact code_join e i k hk hb
    have geo := geometry hn ho e ha i (k+1) long _ (unpack_code hn ho e ha i (k+1) long (by omega))
    rw [← eq] at geo ⊢
    exact move_sound hintOk geo.1 geo.2
  have eq := cyclic_eq (fun i => u.weight (idx i)) (fun i =>
    (moves i).elim Nat.le_of_lt (fun he => he.1.le))
  choose next hnxt using fun i => ((moves i).resolve_left (eq i).not_lt).2
  exact ⟨long,next,fun i => ⟨(hnxt i).1, (hnxt i).2.2.2,
    (hnxt i).2.2.1.trans (hnxt (i+1)).2.1.symm⟩⟩

omit hn ho ha in
private theorem model_progress (s : Bool) : advances 4 (model s) = true := by
  cases s <;> decide +kernel

theorem finish (h : Final u) (last : 11 ≤ n ∧ Occurs e 11 u) :
    ∀ i, Progress (profile e i) (rank e i) := by
  obtain ⟨hlen,idx,hidx⟩ := last
  intro i
  have hf := List.all_eq_true.mp h _ (List.mem_range.mpr (hidx i).1)
  rw [(hidx i).2.1] at hf
  let s := forward (unpack (code e i 11) 0 1)
  have hg : Agree 4 (model s) (profile e i) := by
    intro x y hx hy
    have hc := List.all_eq_true.mp (List.all_eq_true.mp hf x (List.mem_range.mpr hx)) y
      (List.mem_range.mpr hy)
    exact (beq_iff_eq.mp hc).trans (unpack_code hn ho e ha i 11 hlen le_rfl x y (by omega) (by omega))
  have hl := (geometry hn ho e ha i 4 (by omega) _ hg).2
  have hp := advances_sound hl (model_progress s)
  unfold Progress at hp
  rw [hg 0 1 (by decide) (by decide), hg 1 2 (by decide) (by decide)] at hp
  exact hp

end BF.Cert
