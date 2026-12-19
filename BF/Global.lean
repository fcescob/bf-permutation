import BF.Window

namespace BF
open scoped Fin.CommRing

/-- Iterating a unit step reaches every residue, so a nondecreasing function is constant. -/
private theorem constant_of_step {n : ℕ} [NeZero n] {α : Type} [PartialOrder α]
    (f : Fin n → α) (d u : Fin n) (hu : u * d = 1)
    (step : ∀ i, f i ≤ f (i + d)) (i : Fin n) : f i = f 0 := by
  have walk (x : Fin n) (k : ℕ) : f x ≤ f (x + Fin.ofNat n k * d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simpa only [Fin.ofNat_eq_cast, Nat.cast_succ, add_mul, one_mul, ← add_assoc] using
        ih.trans (step (x + Fin.ofNat n k * d))
  have all_le (x y : Fin n) : f x ≤ f y := by
    simpa only [Fin.ofNat_val_eq_self, mul_assoc, hu, mul_one, add_sub_cancel] using
      walk x ((y - x) * u).val
  exact le_antisymm (all_le i 0) (all_le 0 i)

theorem noProgress {n : ℕ} [NeZero n] (hn : 5 ≤ n) (ho : n % 2 = 1)
    (e : Equiv.Perm (Fin n)) (h : ∀ i, Progress (profile e i) (rank e i)) : False := by
  -- Overlapping windows agree on the direction of their common pair.
  let dir (i : Fin n) := forward (profile e i 0 1)
  let s := dir 0
  have same (i : Fin n) : forward (profile e i 0 1) = s := by
    refine constant_of_step dir 1 1 (one_mul _) ?_ i
    intro j
    have overlap : profile e (j + 1) 0 1 = profile e j 1 2 := by
      simp [profile, Fin.ofNat_eq_cast, add_assoc, one_add_one_eq_two]
    exact le_of_eq ((h j).1.symm.trans (congrArg forward overlap.symm))
  let p (i : Fin n) := e.symm (hop s (e i))
  let q (i : Fin n) := e.symm (hop (!s) (e i))
  let t (i : Fin n) := p i - i
  have val1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have val2 : (2 : Fin n).val = 2 := by
    rw [← one_add_one_eq_two, Fin.val_add, val1, Nat.mod_eq_of_lt (by omega)]
  -- The predecessor of i+3 lies strictly between the two successors.
  have bounds (i : Fin n) : 4 ≤ (t i).val ∧ (t i).val < (q (i + 3) - i).val ∧
      (q (i + 3) - i).val < (t (i + 2)).val + 2 := by
    have hi := (h i).2
    simp only [same i, rank, Fin.ofNat_eq_cast, Nat.cast_zero, Nat.cast_ofNat, add_zero] at hi
    refine ⟨hi.1, hi.2.1, hi.2.2.trans_le ?_⟩
    change (p (i + 2) - i).val ≤ (t (i + 2)).val + 2
    rw [show p (i + 2) - i = t (i + 2) + 2 by dsimp [t]; abel, Fin.val_add, val2]
    exact Nat.mod_le _ _
  let u := Fin.ofNat n (n / 2 + 1)
  have hu : u * 2 = 1 := by
    have k : (n / 2 + 1) * 2 = n + 1 := by omega
    simpa [u, Fin.ofNat_eq_cast] using congrArg (Fin.ofNat n) k
  have constT (i : Fin n) : t i = t 0 := by
    apply Fin.ext
    refine constant_of_step (fun j => (t j).val) 2 u hu ?_ i
    intro j
    have := bounds j
    exact show (t j).val ≤ (t (j + 2)).val by omega
  have hp (i : Fin n) : p i = i + t 0 := by
    rw [← constT i]
    exact (add_sub_cancel i (p i)).symm
  -- With constant displacement the middle rank has only one possible value.
  have hit : q 3 = t 0 + 1 := by
    have hb := (bounds 0).2
    rw [zero_add, sub_zero, zero_add, constT 2] at hb
    apply Fin.ext
    rw [Fin.val_add, val1, Nat.mod_eq_of_lt (by omega)]
    omega
  have inv : p (q 3) = 3 := by
    cases hs : s <;> simp [p, q, hop, hs]
  rw [hp, hit] at inv
  have ht : t 0 = 1 := by
    calc
      t 0 = (u * 2) * t 0 := by rw [hu, one_mul]
      _ = u * (t 0 + 1 + t 0 - 1) := by ring
      _ = u * 2 := by rw [inv]; ring
      _ = 1 := hu
  have h4 := (bounds 0).1
  rw [ht, val1] at h4
  omega

theorem unorientSpokes {n : ℕ} [NeZero n] (e : Equiv.Perm (Fin n)) (i : Fin n) (s : Bool)
    (sp : Fin n → Finset (Fin 6)) (rim : Bool → Fin n → Finset (Fin 6))
    (hc : (∀ r j, (rim r j).card = 2) ∧ (∀ j, (sp j).card = 2) ∧
      ∀ (r : Bool) (a : Fin n) (j : Fin 6),
        let x := if r then orient e i s a else a
        (if j ∈ rim r (x-1) then 1 else 0) + (if j ∈ rim r x then 1 else 0) +
          (if j ∈ sp a then 1 else 0) = (1 : ℕ)) :
    ∃ rim' : Bool → Fin n → Finset (Fin 6),
      (∀ r j, (rim' r j).card = 2) ∧ (∀ j, (sp (j-i)).card = 2) ∧
      ∀ (r : Bool) (a : Fin n) (j : Fin 6),
        let x := if r then e a else a
        (if j ∈ rim' r (x-1) then 1 else 0) + (if j ∈ rim' r x then 1 else 0) +
          (if j ∈ sp (a-i) then 1 else 0) = (1 : ℕ) := by
  obtain ⟨hrim, hsp, cover⟩ := hc
  -- On a reflected rim the edge starting at x ends at the image of x.
  let edge (r : Bool) (x : Fin n) :=
    if r then (if s then x - e i else e i - x - 1) else x - i
  refine ⟨fun r x => rim r (edge r x), fun _ _ => hrim _ _, fun _ => hsp _, ?_⟩
  intro r x j
  have hh := cover r (x - i) j
  cases r
  · simpa [edge, sub_right_comm x 1 i] using hh
  · cases s
    · have rev : e i - (e x - 1) - 1 = e i - e x := by abel
      simpa [edge, orient, add_sub_cancel, rev, Nat.add_comm] using hh
    · simpa [edge, orient, add_sub_cancel, sub_right_comm (e x) 1 (e i)] using hh

theorem unorient {n : ℕ} [NeZero n] (e : Equiv.Perm (Fin n)) (i : Fin n) (s : Bool)
    (hc : Cover (orient e i s)) : Cover e := by
  obtain ⟨rim, sp, h⟩ := hc
  obtain ⟨rim', h'⟩ := unorientSpokes e i s sp rim h
  exact ⟨rim', fun a => sp (a - i), h'⟩

end BF
