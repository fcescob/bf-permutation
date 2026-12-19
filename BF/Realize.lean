import BF.Window

/-! Read the symbolic traces in the coordinates of the two oriented odd arcs. -/
namespace BF
namespace Realization

variable {n : ℕ} [NeZero n] {e f : Equiv.Perm (Fin n)} {i : Fin n} {s : Bool}

private def pos (f : Equiv.Perm (Fin n)) (x : ℕ) := f (Fin.ofNat n x)

private theorem small {x : ℕ} (hx : x < n) : (Fin.ofNat n x).val = x := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hx]

private theorem pos_eq {x y : ℕ} (hx : x < n) (hy : y < n) :
    pos f x = pos f y ↔ x = y := by
  rw [pos, pos, f.injective.eq_iff, Fin.ext_iff, small hx, small hy]

private theorem origin (e : Equiv.Perm (Fin n)) (i : Fin n) (s : Bool) :
    orient e i s 0 = 0 := by
  cases s <;> simp [orient]

omit [NeZero n] in
private theorem parity (ho : n % 2 = 1) (z : Fin n) :
    forward (encode n z.val) = decide (z.val % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [forward, beq_iff_eq, decide_eq_true_eq, encode]
  split_ifs <;> constructor <;> intro <;> first | contradiction | omega

private theorem oriented_dist (ho : n % 2 = 1) (hf : f = orient e i s)
    {x y : ℕ} (hx : x < n) (hy : y < n) :
    dOdd (profile e i) s x y = decide ((pos f y - pos f x).val % 2 = 1) := by
  let z := e (i + Fin.ofNat n y) - e (i + Fin.ofNat n x)
  have hz : z = 0 ↔ x = y := by
    unfold z
    rw [sub_eq_zero, e.injective.eq_iff, add_right_inj, Fin.ext_iff, small hy, small hx, eq_comm]
  have hd : pos f y - pos f x = if s then z else -z := by
    cases s <;> simp [pos, hf, orient, z]
  rw [hd, dOdd, profile, parity ho]
  change (x != y && (decide (z.val % 2 = 1) == s)) = _
  by_cases h : x = y
  · simp [h, hz.mpr h]
  have hne := mt hz.mp h
  have hz' : z.val ≠ 0 := fun h0 => hne (Fin.ext h0)
  rw [bne_iff_ne.mpr h, Bool.true_and]
  cases s
  · rw [ite_eq_right (by decide), Fin.val_neg, ite_eq_right hne]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  · simp

private theorem odd_end (ho : n % 2 = 1) (e : Equiv.Perm (Fin n)) (i : Fin n)
    (d : Fin n) (hd : d.val % 2 = 1) :
    (orient e i (forward (profile e i 0 d.val)) d).val % 2 = 1 := by
  let s := forward (profile e i 0 d.val)
  have h := oriented_dist (s := s) (e := e) (i := i) ho rfl (NeZero.pos n) d.isLt
  have h0 : 0 ≠ d.val := by omega
  have hne : (0 != d.val) = true := bne_iff_ne.mpr h0
  simpa [dOdd, pos, origin, s, hne] using h.symm

omit [NeZero n] in
private theorem residue (z w : Fin n) :
    (z - w).val = if w.val ≤ z.val then z.val - w.val else n - w.val + z.val := by
  rw [Fin.val_sub]
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]

-- The xor of the two step parities changes on wrapping, since n is odd.
private theorem less (ho : n % 2 = 1) (hf : f = orient e i s)
    {x y : ℕ} (hx : x < n) (hy : y < n) :
    dLess (profile e i) s x y = decide ((pos f x).val < (pos f y).val) := by
  have h0 : pos f 0 = 0 := by simp [pos, hf, origin]
  rw [dLess, oriented_dist ho hf (NeZero.pos n) hx, oriented_dist ho hf hx hy,
    oriented_dist ho hf (NeZero.pos n) hy, h0, sub_zero, sub_zero, residue]
  have he : x = y ↔ (pos f x).val = (pos f y).val := by
    rw [Fin.val_inj, pos_eq hx hy]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, ne_eq, he]
  by_cases h : (pos f y).val % 2 = 1 <;>
    simp [h, bne_iff_ne, ne_eq] <;> split <;> omega

private theorem unit (hn : 3 ≤ n) (x y : Fin n) (b : Bool) :
    unitAt (encode n (y - x).val) b = true ↔ hop b x = y := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hm : (-1 : Fin n).val = n-1 := by
    rw [Fin.val_neg, ite_eq_right (by intro h; rw [h] at h1; simp at h1), h1]
  cases b
  · have h : x - 1 = y ↔ y - x = -1 := by
      rw [sub_eq_iff_eq_add', ← neg_sub, neg_inj, sub_eq_iff_eq_add', add_comm]
    rw [hop, ite_eq_right (by decide), h, Fin.ext_iff, hm]
    simp only [unitAt, Bool.false_eq_true, ite_false, beq_iff_eq, encode]
    split_ifs <;> constructor <;> intro <;> first | contradiction | omega
  · have h : x + 1 = y ↔ y - x = 1 := by
      rw [sub_eq_iff_eq_add, add_comm, eq_comm]
    rw [hop, ite_eq_left rfl, h, Fin.ext_iff, h1]
    simp only [unitAt, ite_true, beq_iff_eq, encode]
    split_ifs <;> constructor <;> intro <;> first | contradiction | omega

private theorem rank_lt (e : Equiv.Perm (Fin n)) (i : Fin n) (p : Port) :
    rank e i p < n := Fin.isLt _

private theorem rank_unit (hn : 3 ≤ n) (e : Equiv.Perm (Fin n)) (i : Fin n)
    (p : Port) {y : ℕ} (hy : y < n) :
    unitAt (profile e i p.1 y) p.2 = true ↔ rank e i p = y := by
  rw [profile, unit hn, rank, ← Equiv.symm_apply_eq, ← sub_eq_iff_eq_add', Fin.ext_iff, small hy]

private theorem next (hn : 3 ≤ n) (e : Equiv.Perm (Fin n)) (i : Fin n)
    {d : ℕ} (hd : d < n) (p : Port) :
    nextD (profile e i) d p = if rank e i p ≤ d then some (rank e i p) else none := by
  unfold nextD
  cases h : (List.range (d+1)).find? (fun y => unitAt (profile e i p.1 y) p.2) with
  | none =>
    rw [ite_eq_right]
    intro hr
    exact List.find?_eq_none.mp h _ (List.mem_range.mpr (by omega))
      ((rank_unit hn e i p (rank_lt e i p)).mpr rfl)
  | some y =>
    have hy := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hu := List.find?_some h
    have hr := (rank_unit hn e i p (by omega : y < n)).mp hu
    rw [hr, ite_eq_left (by omega)]

variable {a : Arcs n}

private theorem base (a : Arcs n) : pos a.f 0 = 0 := by
  apply Fin.ext
  exact a.zero _ (small (NeZero.pos n))

private theorem last (a : Arcs n) : pos a.f a.d.val = a.f a.d := by
  rw [pos, Fin.ofNat_val_eq_self]

-- A name is always a C-coordinate; on D its position has to be read through f.
private def site (a : Arcs n) (r : Bool) (x : ℕ) : Slot n :=
  (r, if r then pos a.f x else Fin.ofNat n x)

private theorem corner (a : Arcs n) (r : Bool) {x : ℕ} (hx : x < n) :
    a.corner (site a r x) = (x == 0 || x == a.d.val) := by
  cases r
  · simp [site, Arcs.corner, Arcs.len, Nat.mod_eq_of_lt hx]
  · have h₀ : (pos a.f x).val = 0 ↔ x = 0 := by
      change (pos a.f x).val = (0 : Fin n).val ↔ x = 0
      rw [Fin.val_inj, ← base a, pos_eq hx (NeZero.pos n)]
    have hd : (pos a.f x).val = (a.f a.d).val ↔ x = a.d.val := by
      rw [Fin.val_inj, ← last a, pos_eq hx a.d.isLt]
    apply Bool.eq_iff_iff.mpr
    simp [site, Arcs.corner, Arcs.len, h₀, hd]

private theorem spoke (a : Arcs n) (r : Bool) (x : ℕ) :
    a.spoke (site a r x) = site a (!r) x := by
  cases r <;> simp [site, Arcs.spoke, pos]

private def jump (x : ℕ) := if x % 2 = 0 then x+1 else x-1

private theorem jump_le {x d : ℕ} (hx : x ≤ d) (hd : d % 2 = 1) : jump x ≤ d := by
  unfold jump
  split <;> omega

private theorem stepC (a : Arcs n) {x : ℕ} (hx : x ≤ a.d.val) :
    Arcs.step (site a false x) = site a false (jump x) := by
  have hy := lt_of_le_of_lt (jump_le hx a.oddC) a.d.isLt
  simp only [site, Bool.false_eq_true, ite_false, Arcs.step, small (lt_of_le_of_lt hx a.d.isLt)]
  unfold jump at hy
  rw [dite_eq_left hy]
  exact Prod.ext rfl (Fin.ext (small hy).symm)

private theorem jump_hop (hn : 3 ≤ n) (z : Fin n) (hj : jump z.val < n) :
    Fin.ofNat n (jump z.val) = hop (!(decide (z.val % 2 = 1))) z := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  apply Fin.ext
  rw [small hj]
  unfold jump at hj ⊢
  by_cases hp : z.val % 2 = 0
  · have h : z.val % 2 ≠ 1 := by omega
    rw [ite_eq_left hp] at hj ⊢
    simp only [hop, h, decide_false, Bool.not_false, ite_true, Fin.val_add, h1,
      Nat.mod_eq_of_lt hj]
  · have h : z.val % 2 = 1 := by omega
    rw [ite_eq_right hp]
    simp only [hop, h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
      residue, h1, ite_eq_left (show 1 ≤ z.val by omega)]

private theorem neighbor (hf : f = orient e i s) (x : ℕ) (b : Bool) :
    pos f (rank e i (x, s != b)) = hop (!b) (pos f x) := by
  cases s <;> cases b <;>
    simp [pos, rank, hf, orient, hop, add_sub_cancel, add_comm] <;> abel

private theorem stepD (hn : 3 ≤ n) (hf : a.f = orient e i s)
    {x : ℕ} (hx : x < n) (hr : (pos a.f x).val ≤ (a.f a.d).val) :
    Arcs.step (site a true x) =
      site a true (rank e i (x, s != dOdd (profile e i) s 0 x)) := by
  have hy := lt_of_le_of_lt (jump_le hr a.oddD) (a.f a.d).isLt
  simp only [site, ite_true, Arcs.step]
  unfold jump at hy
  rw [dite_eq_left hy, neighbor hf, oriented_dist a.oddN hf (NeZero.pos n) hx, base, sub_zero,
    ← jump_hop hn _ hy]
  exact Prod.ext rfl (Fin.ext (small hy).symm)

-- Valid contacts lie strictly beyond the corresponding odd arc.
private def Valid (a : Arcs n) (e : Equiv.Perm (Fin n)) (i : Fin n) : End → Prop
  | .corner _ => True
  | .C p => a.d.val < rank e i p
  | .D x => x < n ∧ (a.f a.d).val < (pos a.f x).val

private def value (a : Arcs n) (e : Equiv.Perm (Fin n)) (i : Fin n) : End → ℕ
  | .corner j => j*n
  | .C p => n - rank e i p
  | .D x => 2*n + (pos a.f x).val - (a.f a.d).val

private def Result (a : Arcs n) (e : Equiv.Perm (Fin n)) (i : Fin n)
    (m : Option End) (v : Slot n) : Prop :=
  match m with
  | none => a.corner v = true
  | some z => a.corner v = false ∧ Valid a e i z ∧ a.key v = value a e i z

private theorem outsideC (a : Arcs n) (p : Port) (h : a.d.val < rank e i p) :
    Result a e i (some (.C p)) (site a false (rank e i p)) := by
  have hr := rank_lt e i p
  refine ⟨?_, h, ?_⟩
  · rw [corner a false hr]
    simp only [Bool.eq_false_iff, ne_eq, Bool.or_eq_true, beq_iff_eq]
    omega
  · simp only [site, Arcs.key, Arcs.len, value, Bool.false_eq_true, ite_false, small hr]
    split_ifs <;> omega

private theorem outsideD (a : Arcs n) {x : ℕ} (hx : x < n) (h : (a.f a.d).val < (pos a.f x).val) :
    Result a e i (some (.D x)) (site a true x) := by
  refine ⟨?_, ⟨hx, h⟩, ?_⟩
  · simp only [Arcs.corner, site, ite_true, Arcs.len, Bool.eq_false_iff,
      ne_eq, Bool.or_eq_true, beq_iff_eq]
    omega
  · simp only [site, Arcs.key, Arcs.len, value, ite_true]
    split <;> omega

-- The current name is inside [0,d]. On a D turn its D-coordinate is
-- inside the odd D arc as well. A timeout cannot supply a symbolic result.
private theorem simulate (hn : 3 ≤ n) (hf : a.f = orient e i s) (fuel : ℕ)
    (r : Bool) (x : ℕ) (hx : x ≤ a.d.val)
    (hr : r = true → (pos a.f x).val ≤ (a.f a.d).val)
    {m : Option End} (ht : traceSym (profile e i) a.d.val s fuel r x = some m) :
    ∃ v, a.trace fuel (site a r x) = some v ∧ Result a e i m v := by
  induction fuel generalizing r x with
  | zero => simp [traceSym] at ht
  | succ k ih =>
    cases r with
    | false =>
      let y := jump x
      have hy : y ≤ a.d.val := jump_le hx a.oddC
      have hy' := lt_of_le_of_lt hy a.d.isLt
      rw [traceSym] at ht
      change (if y == 0 || y == a.d.val then some none else
        if dLess (profile e i) s a.d.val y then some (some (.D y))
        else traceSym (profile e i) a.d.val s k true y) = some m at ht
      rw [Arcs.trace, stepC a hx, corner a false hy']
      by_cases hc : (y == 0 || y == a.d.val) = true
      · rw [ite_eq_left hc] at ht ⊢
        cases ht
        exact ⟨_, rfl, (corner a false hy').trans hc⟩
      rw [ite_eq_right hc] at ht ⊢
      simp only [less a.oddN hf a.d.isLt hy', last, decide_eq_true_eq] at ht
      rw [spoke]
      change ∃ v, (if (a.f a.d).val < (pos a.f y).val then some (site a true y)
        else a.trace k (site a true y)) = some v ∧ Result a e i m v
      by_cases hd : (a.f a.d).val < (pos a.f y).val
      · rw [ite_eq_left hd] at ht ⊢
        cases ht
        exact ⟨_, rfl, outsideD a hy' hd⟩
      · rw [ite_eq_right hd] at ht ⊢
        exact ih true y hy (fun _ => le_of_not_gt hd) ht
    | true =>
      let p : Port := (x, s != dOdd (profile e i) s 0 x)
      have hq := rank_lt e i p
      rw [traceSym] at ht
      change (match nextD (profile e i) a.d.val p with
        | none => some (some (.C p))
        | some y => if y == 0 || y == a.d.val then some none
          else traceSym (profile e i) a.d.val s k false y) = some m at ht
      rw [next hn e i a.d.isLt p] at ht
      rw [Arcs.trace, stepD hn hf (lt_of_le_of_lt hx a.d.isLt) (hr rfl), corner a true hq]
      by_cases h : rank e i p ≤ a.d.val
      · rw [ite_eq_left h] at ht
        dsimp only at ht
        by_cases hc : (rank e i p == 0 || rank e i p == a.d.val) = true
        · rw [ite_eq_left hc] at ht ⊢
          cases ht
          exact ⟨_, rfl, (corner a true hq).trans hc⟩
        rw [ite_eq_right hc] at ht ⊢
        rw [spoke]
        simp only [Bool.not_true, site, Arcs.len, Bool.false_eq_true, ite_false]
        rw [small hq, ite_eq_right (not_lt.mpr h)]
        exact ih false _ h (by simp) ht
      · rw [ite_eq_right h] at ht
        cases ht
        have hc : ¬ (rank e i p == 0 || rank e i p == a.d.val) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]
          omega
        rw [ite_eq_right hc, spoke]
        simp only [Bool.not_true, site, Arcs.len, Bool.false_eq_true, ite_false]
        rw [small hq, ite_eq_left (lt_of_not_ge h)]
        exact ⟨_, rfl, outsideC a p (lt_of_not_ge h)⟩

private def order (e : Equiv.Perm (Fin n)) (i : Fin n) (s : Bool) :=
  earlier (profile e i) s (fun p q => decide (rank e i p < rank e i q))

-- The open C interval is read backwards between corners 0 and 1, the
-- open D interval forwards between corners 2 and 3.
private theorem ordered (hf : a.f = orient e i s) {x y : End}
    (hx : Valid a e i x) (hy : Valid a e i y) :
    order e i s x y = decide (value a e i x < value a e i y) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  cases x <;> cases y <;> simp only [Valid, order, earlier] at hx hy ⊢
  all_goals try rw [decide_eq_true_eq]
  all_goals simp only [region, value]
  · rw [Nat.mul_lt_mul_right (NeZero.pos n)]
    omega
  · rename_i j p
    have := rank_lt e i p
    cases j <;> simp only [Nat.succ_mul, Nat.zero_mul] <;> omega
  · rename_i j x
    rcases j with _ | _ | _ | j <;> simp only [Nat.succ_mul, Nat.zero_mul] <;> omega
  · rename_i p j
    have := rank_lt e i p
    cases j <;> simp only [Nat.succ_mul, Nat.zero_mul] <;> omega
  · rename_i p q
    have hp := rank_lt e i p
    have hq := rank_lt e i q
    omega
  · omega
  · rename_i x j
    rcases j with _ | _ | _ | j <;> simp only [Nat.succ_mul, Nat.zero_mul] <;> omega
  · omega
  · rw [less a.oddN hf hx.1 hy.1, decide_eq_true_eq]
    omega

private def Aligned (a : Arcs n) (e : Equiv.Perm (Fin n)) (i : Fin n)
    (p : End × End) (k : ℕ × ℕ) : Prop :=
  Valid a e i p.1 ∧ Valid a e i p.2 ∧
    k.1 = value a e i p.1 ∧ k.2 = value a e i p.2

private theorem crossed (hf : a.f = orient e i s) {p q : End × End} {k l : ℕ × ℕ}
    (hp : Aligned a e i p k) (hq : Aligned a e i q l) :
    crosses (order e i s) p q = cross k l := by
  obtain ⟨hp₁, hp₂, hk₁, hk₂⟩ := hp
  obtain ⟨hq₁, hq₂, hl₁, hl₂⟩ := hq
  simp only [crosses, cross, between, hk₁, hk₂, hl₁, hl₂, ordered hf hp₁ hq₁,
    ordered hf hp₁ hq₂, ordered hf hp₂ hq₁, ordered hf hp₂ hq₂, ordered hf hq₁ hp₁,
    ordered hf hq₁ hp₂, ordered hf hq₂ hp₁, ordered hf hq₂ hp₂]

private theorem checked (hf : a.f = orient e i s)
    {ms : List (End × End)} {ks : List (ℕ × ℕ)} (h : List.Forall₂ (Aligned a e i) ms ks) :
    wins (order e i s) ms = passes ks := by
  cases h with
  | nil => rfl
  | cons hp h =>
    cases h with
    | nil => rfl
    | cons hq h =>
      cases h with
      | nil => exact crossed hf hp hq
      | cons hr h =>
        cases h with
        | nil => rfl
        | cons ht h =>
          cases h with
          | nil =>
            rw [wins, passes, crossed hf hp hq, crossed hf hr ht, crossed hf hp hr,
              crossed hf hq ht, crossed hf hp ht, crossed hf hq hr]
          | cons => rfl

private def symbolic (z : Option End × ℕ) : Option (End × End) :=
  z.1.map fun u => (.corner z.2, u)

private def actual (a : Arcs n) (z : Slot n × Option (Slot n)) : Option (ℕ × ℕ) := do
  let u ← z.2
  if a.corner u then none else some (a.key z.1, a.key u)

private def Hit (a : Arcs n) (e : Equiv.Perm (Fin n)) (i : Fin n)
    (z : Option End × ℕ) (t : Slot n × Option (Slot n)) : Prop :=
  a.key t.1 = z.2*n ∧ ∃ u, t.2 = some u ∧ Result a e i z.1 u

-- Filtering erases exactly the corner-to-corner paths on both sides.
private theorem contacts {xs : List (Option End × ℕ)} {ys : List (Slot n × Option (Slot n))}
    (h : List.Forall₂ (Hit a e i) xs ys) :
    ys.all (fun t => t.2.isSome) = true ∧
      List.Forall₂ (Aligned a e i) (xs.filterMap symbolic) (ys.filterMap (actual a)) := by
  induction h with
  | nil => exact ⟨rfl, .nil⟩
  | @cons z t xs ys h _ ih =>
    rcases z with ⟨m, j⟩
    rcases t with ⟨v, t⟩
    obtain ⟨hk, u, ht, hr⟩ := h
    change t = some u at ht
    subst t
    refine ⟨?_, ?_⟩
    · simp [ih.1]
    · cases m with
      | none =>
        change a.corner u = true at hr
        have hu : actual a (v, some u) = none := by simp [actual, hr]
        rw [List.filterMap_cons, List.filterMap_cons, hu]
        exact ih.2
      | some x =>
        obtain ⟨hc, hx, hu⟩ := hr
        have hw : actual a (v, some u) = some (a.key v, a.key u) := by simp [actual, hc]
        rw [List.filterMap_cons, List.filterMap_cons, hw]
        exact List.Forall₂.cons (a := (.corner j, x)) (b := (a.key v, a.key u))
          ⟨trivial, hx, hk, hu⟩ ih.2

private theorem four {g : Profile} {d : ℕ} {ms : List (End × End)} (hm : marks g d = some ms) :
    let s := forward (g 0 d)
    ∃ m₀ m₁ m₂ m₃,
      traceSym g d s 10 false 0 = some m₀ ∧ traceSym g d s 10 false d = some m₁ ∧
      traceSym g d s 10 true d = some m₂ ∧ traceSym g d s 10 true 0 = some m₃ ∧
      ms = [(m₀,0), (m₁,1), (m₂,2), (m₃,3)].filterMap symbolic := by
  let s := forward (g 0 d)
  let t := traceSym g d s 10
  change (do
    let ends ← [(false,0), (false,d), (true,d), (true,0)].mapM (fun p => t p.1 p.2)
    pure (ends.zipIdx.filterMap symbolic)) = some ms at hm
  cases h₀ : t false 0 with
  | none => simp [List.mapM_cons, h₀] at hm
  | some m₀ =>
    cases h₁ : t false d with
    | none => simp [List.mapM_cons, h₀, h₁] at hm
    | some m₁ =>
      cases h₂ : t true d with
      | none => simp [List.mapM_cons, h₀, h₁, h₂] at hm
      | some m₂ =>
        cases h₃ : t true 0 with
        | none => simp [List.mapM_cons, h₀, h₁, h₂, h₃] at hm
        | some m₃ =>
          refine ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, ?_⟩
          simpa [List.mapM_cons, h₀, h₁, h₂, h₃, List.zipIdx_cons] using hm.symm

private theorem starts (a : Arcs n) :
    a.corners = [site a false 0, site a false a.d.val, site a true a.d.val, site a true 0] := by
  simp [Arcs.corners, site, base, last]

private theorem hit (hn : 3 ≤ n) (hf : a.f = orient e i s)
    {r : Bool} {x j : ℕ} {m : Option End}
    (ht : traceSym (profile e i) a.d.val s 10 r x = some m)
    (hx : x ≤ a.d.val) (hr : r = true → (pos a.f x).val ≤ (a.f a.d).val)
    (hk : a.key (site a r x) = j*n) :
    Hit a e i (m,j) (site a r x, a.trace 10 (site a r x)) :=
  ⟨hk, simulate hn hf 10 r x hx hr ht⟩

private theorem test_sound (hn : 3 ≤ n)
    (hf : a.f = orient e i (forward (profile e i 0 a.d.val)))
    (h : trial (profile e i) a.d.val (fun p q => decide (rank e i p < rank e i q)) = true) :
    a.test 10 = true := by
  cases hm : marks (profile e i) a.d.val with
  | none => simp [trial, hm] at h
  | some ms =>
    rw [trial, hm] at h
    obtain ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, rfl⟩ := four hm
    let ends := a.corners.map fun v => (v, a.trace 10 v)
    have hits : List.Forall₂ (Hit a e i) [(m₀,0), (m₁,1), (m₂,2), (m₃,3)] ends := by
      have dc : a.d.val ≠ 0 := by have := a.oddC; omega
      have dd : (a.f a.d).val ≠ 0 := by have := a.oddD; omega
      unfold ends
      rw [starts]
      refine .cons (hit hn hf h₀ (Nat.zero_le _) (by simp) ?_) <|
        .cons (hit hn hf h₁ le_rfl (by simp) ?_) <|
        .cons (hit hn hf h₂ le_rfl (by simp [last]) ?_) <|
        .cons (hit hn hf h₃ (Nat.zero_le _) (by simp [base]) ?_) .nil
      all_goals simp [Arcs.key, Arcs.len, site, base, last, dc, dd]
    obtain ⟨hall, hms⟩ := contacts hits
    change (ends.all (fun t => t.2.isSome) && passes (ends.filterMap (actual a))) = true
    rw [hall, Bool.true_and, ← checked hf hms]
    exact h

end Realization

open Realization in
theorem realize {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ho : n % 2 = 1)
    (e : Equiv.Perm (Fin n)) (i : Fin n) (d : ℕ) (hd : d < n) (hs : d ∈ [1,3,5,7])
    (h : trial (profile e i) d (fun p q => decide (rank e i p < rank e i q)) = true) :
    ∃ a : Arcs n, a.f = orient e i (forward (profile e i 0 d)) ∧ a.d.val = d ∧ a.test 10 = true := by
  have hod : d % 2 = 1 := by simp at hs; omega
  let s := forward (profile e i 0 d)
  let a : Arcs n := {
    f := orient e i s
    d := ⟨d,hd⟩
    zero := by
      intro x hx
      have h0 : x = 0 := Fin.ext hx
      rw [h0, origin, Fin.val_zero]
    oddC := hod
    oddD := odd_end ho e i ⟨d,hd⟩ hod
    oddN := ho
  }
  exact ⟨a, rfl, rfl, test_sound hn (e := e) (i := i) rfl h⟩

end BF
