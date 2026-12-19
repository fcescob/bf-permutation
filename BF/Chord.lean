import BF.Core

namespace BF
namespace Chord

private structure Diagram (V : Type) where
  key : V → ℕ
  mate : V → V
  inj : Function.Injective key
  flip : Function.Involutive mate
  diff : ∀ v, mate v ≠ v

private def flag (b : Bool) : Bit := if b then 1 else 0

private lemma twice (b : Bit) : b + b = 0 := by
  revert b; decide

/-- An increment is present just after the first visit through the second visit. -/
private def active (a b k : ℕ) : Bit := if a < k ∧ k ≤ b then 1 else 0

private lemma interval_cross (a b c e : ℕ) (ab : a < b) (ce : c < e)
    (ac : a ≠ c) (ae : a ≠ e) (bc : b ≠ c) (be : b ≠ e) :
    active c e a + active c e b = flag (cross (a,b) (c,e)) ∧
    active c e a + active c e b = active a b c + active a b e := by
  have xor_true (x y : Bool) : ((x != y) = true) ↔ ¬ (x = true ↔ y = true) := by
    cases x <;> cases y <;> decide
  simp only [flag, active, cross, between, xor_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor <;> split_ifs <;> first | omega | decide

private lemma interval_step (a b v w : ℕ) (ab : a < b)
    (h : ((a ≤ v ↔ a < w) ∧ (b ≤ v ↔ b < w)) ∨ (b ≤ v ∧ w ≤ a)) :
    active a b v + (if v = a ∨ v = b then 1 else 0) = active a b w := by
  unfold active
  split_ifs <;> first | omega | decide

namespace Diagram
variable {V : Type} (d : Diagram V)

/-- Index the chords by their earlier visits. -/
private abbrev Index := {v : V // d.key v < d.key (d.mate v)}

private def idx (v : V) : d.Index :=
  if h : d.key v < d.key (d.mate v) then ⟨v,h⟩ else
    ⟨d.mate v, by
      rw [d.flip v]
      exact lt_of_le_of_ne (le_of_not_gt h) (fun e => d.diff v (d.inj e))⟩

private lemma idx_val (v : V) : (d.idx v).val = v ∨ (d.idx v).val = d.mate v := by
  unfold idx; split <;> simp

private lemma idx_mate (v : V) : d.idx (d.mate v) = d.idx v := by
  apply Subtype.ext
  have ne : d.key (d.mate v) ≠ d.key v := fun e => d.diff v (d.inj e)
  have ee := congrArg d.key (d.flip v)
  unfold idx
  split_ifs <;> first | rfl | exact d.flip v | omega

private lemma idx_iff (v : V) (i : d.Index) :
    d.idx v = i ↔ v = i.val ∨ v = d.mate i.val := by
  constructor
  · rintro rfl
    rcases d.idx_val v with e | e
    · exact .inl e.symm
    · exact .inr (by rw [e, d.flip v])
  · have hi : d.idx i.val = i := by simp [idx, i.property]
    rintro (rfl | rfl)
    · exact hi
    · rw [d.idx_mate, hi]

private lemma same_idx (v w : V) : d.idx v = d.idx w ↔ v = w ∨ d.mate v = w := by
  rw [eq_comm, d.idx_iff]
  rcases d.idx_val v with e | e <;> rw [e]
  · simp only [eq_comm]
  · rw [d.flip v, or_comm]; simp only [eq_comm]

private lemma different (i j : d.Index) (h : i ≠ j) :
    d.key i.val ≠ d.key j.val ∧ d.key i.val ≠ d.key (d.mate j.val) ∧
    d.key (d.mate i.val) ≠ d.key j.val ∧ d.key (d.mate i.val) ≠ d.key (d.mate j.val) := by
  have hi := i.property
  have hj := j.property
  refine ⟨fun e => h (Subtype.ext (d.inj e)), ?_, ?_,
    fun e => h (Subtype.ext (d.flip.injective (d.inj e)))⟩
  · intro e
    rw [d.inj e, d.flip j.val] at hi
    exact (lt_asymm hi hj)
  · intro e
    rw [← d.inj e, d.flip i.val] at hj
    exact (lt_asymm hi hj)

private def ends (v : V) := (d.key v, d.key (d.mate v))

private lemma idx_cross (v w : V) :
    cross (d.ends (d.idx v).val) (d.ends (d.idx w).val) = cross (d.ends v) (d.ends w) := by
  rcases d.idx_val v with e | e <;> rcases d.idx_val w with f | f <;>
    rw [e, f] <;> simp only [ends, cross, d.flip v, d.flip w, between, Bool.or_comm, bne_comm] <;> rfl

private lemma idx_pass (cs : List V) :
    passes ((cs.map d.idx).map fun i => d.ends i.val) = passes (cs.map d.ends) := by
  match cs with
  | [] | [_] | [_,_,_] | _::_::_::_::_::_ => rfl
  | [_,_] | [_,_,_,_] => simp only [List.map_cons, List.map_nil, passes, d.idx_cross]

private lemma idx_nodup (cs : List V) (hn : cs.Nodup) (hm : ∀ v ∈ cs, d.mate v ∉ cs) :
    (cs.map d.idx).Nodup := by
  apply hn.map_on
  intro v hv w hw e
  rcases (d.same_idx v w).mp e with h | h
  · exact h
  · exact (hm v hv (h.symm ▸ hw)).elim

private def coeff (v : V) (j : d.Index) := active (d.key j.val) (d.key (d.mate j.val)) (d.key v)

private def entry (i j : d.Index) := d.coeff i.val j + d.coeff (d.mate i.val) j

private lemma entry_off (i j : d.Index) (h : i ≠ j) :
    d.entry i j = flag (cross (d.ends i.val) (d.ends j.val)) ∧ d.entry i j = d.entry j i := by
  obtain ⟨ac, ae, bc, be⟩ := d.different i j h
  exact interval_cross _ _ _ _ i.property j.property ac ae bc be

private lemma entry_symm (i j : d.Index) : d.entry i j = d.entry j i := by
  by_cases e : i = j
  · rw [e]
  · exact (d.entry_off i j e).2

variable [Fintype V]

private def T : (d.Index → Bit) →ₗ[Bit] (d.Index → Bit) where
  toFun x i := ∑ j, d.entry i j * x j
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [Finset.mul_sum, mul_left_comm]

private lemma alternating (x y : d.Index → Bit) :
    ∑ i, (x i * d.T y i + y i * d.T x i) = 0 := by
  have e : ∑ i, x i * d.T y i = ∑ i, y i * d.T x i := by
    change (∑ i, x i * ∑ j, d.entry i j * y j) = ∑ i, y i * ∑ j, d.entry i j * x j
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [d.entry_symm j i]; ring
  rw [Finset.sum_add_distrib, e, twice]

private def incoming (x : d.Index → Bit) (v : V) : Bit := ∑ j, d.coeff v j * x j

private lemma reading (x : d.Index → Bit) (v : V) :
    d.T x (d.idx v) = d.incoming x v + d.incoming x (d.mate v) := by
  change (∑ j, d.entry (d.idx v) j * x j) = _
  unfold entry incoming
  simp_rw [add_mul, Finset.sum_add_distrib]
  rcases d.idx_val v with e | e
  · rw [e]
  · rw [e, d.flip v, add_comm]

variable [DecidableEq V]

private lemma advance (x : d.Index → Bit) (v w : V)
    (h : (∀ z, d.key z ≤ d.key v ↔ d.key z < d.key w) ∨
      ((∀ z, d.key z ≤ d.key v) ∧ (∀ z, d.key w ≤ d.key z))) :
    d.incoming x v + x (d.idx v) = d.incoming x w := by
  have e (j : d.Index) :
      d.coeff v j + (if d.idx v = j then 1 else 0) = d.coeff w j := by
    simp only [d.idx_iff, ← d.inj.eq_iff]
    apply interval_step _ _ _ _ j.property
    rcases h with hn | ⟨hl, hf⟩
    · exact .inl ⟨hn _, hn _⟩
    · exact .inr ⟨hl _, hf _⟩
  unfold incoming
  simp_rw [← e, add_mul, Finset.sum_add_distrib]
  simp

/-- A successful test chooses two disjoint halves with a nonsingular cross-block. -/
private def Splits (s : Finset d.Index) : Prop :=
  ∃ A B : Finset d.Index, A ∪ B = s ∧ Disjoint A B ∧ A.card = B.card ∧ A.card ≤ 2 ∧
    ∀ x : d.Index → Bit, (∀ i, i ∉ B → x i = 0) → (∀ i ∈ A, d.T x i = 0) → x = 0

private lemma split_zero : d.Splits ∅ := by
  refine ⟨∅, ∅, by simp, by simp, rfl, by simp, ?_⟩
  intro x hx _
  exact funext fun i => hx i (by simp)

private lemma split_two (a b : d.Index) (ab : a ≠ b)
    (hp : cross (d.ends a.val) (d.ends b.val) = true) : d.Splits {a,b} := by
  refine ⟨{a}, {b}, by simp, by simp [ab], by simp, by simp, ?_⟩
  intro x hx hz
  have e := hz a (by simp)
  change (∑ j, d.entry a j * x j) = 0 at e
  rw [Finset.sum_eq_single b (fun j _ hj => by rw [hx j (by simpa using hj), mul_zero])
    (by simp), (d.entry_off _ _ ab).1, hp] at e
  funext j
  by_cases hj : j = b
  · subst j; simpa [flag] using e
  · exact hx j (by simpa using hj)

private lemma supported (x : d.Index → Bit) (c e : d.Index) (ce : c ≠ e)
    (hx : ∀ i, i ∉ ({c,e} : Finset d.Index) → x i = 0) (i : d.Index) :
    d.T x i = d.entry i c * x c + d.entry i e * x e := by
  change (∑ j, d.entry i j * x j) = _
  rw [← Finset.sum_subset (Finset.subset_univ {c,e}) (fun j _ hj => by rw [hx j hj, mul_zero])]
  simp [ce]

private lemma kernel_two (a b c e u v : Bit) (h : a * e + b * c = 1)
    (hu : a * u + b * v = 0) (hv : c * u + e * v = 0) : u = 0 ∧ v = 0 := by
  revert a b c e u v; decide

private lemma split_four (a b c e : d.Index) (hn : [a,b,c,e].Nodup)
    (hd : d.entry a c * d.entry b e + d.entry a e * d.entry b c = 1) :
    d.Splits {a,b,c,e} := by
  simp at hn
  obtain ⟨⟨ab, ac, ae⟩, ⟨bc, be⟩, ce⟩ := hn
  refine ⟨{a,b}, {c,e}, by ext; simp; tauto, by simp [Ne.symm ac, Ne.symm ae, Ne.symm bc, Ne.symm be],
    by simp [ab, ce], by simp [ab], ?_⟩
  intro x hx hz
  have ha := hz a (by simp)
  have hb := hz b (by simp)
  rw [d.supported x c e ce hx] at ha hb
  obtain ⟨hc, he⟩ := kernel_two _ _ _ _ _ _ hd ha hb
  funext i
  by_cases hi : i ∈ ({c,e} : Finset d.Index)
  · simp at hi
    rcases hi with rfl | rfl <;> assumption
  · exact hx i hi

private lemma det_flag (a b c e : Bool) (h : ((a && b) != (c && e)) = true) :
    flag a * flag b + flag c * flag e = 1 := by
  revert a b c e; decide

private lemma split_pass (s : List d.Index) (hn : s.Nodup)
    (hp : passes (s.map fun i => d.ends i.val) = true) : d.Splits s.toFinset := by
  match s with
  | [] => exact d.split_zero
  | [_] | [_,_,_] | _::_::_::_::_::_ => contradiction
  | [a,b] =>
    simp at hn
    simpa using d.split_two a b hn hp
  | [a,b,c,e] =>
    have hne := hn
    simp at hne
    obtain ⟨⟨ab, ac, ae⟩, ⟨bc, be⟩, ce⟩ := hne
    simp only [List.map_cons, List.map_nil, passes, Bool.or_eq_true] at hp
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
    rcases hp with h | h
    · rw [show ({a,b,c,e} : Finset d.Index) = {a,e,b,c} by ext; simp; tauto]
      apply d.split_four a e b c (by simp [ab, ac, ae, Ne.symm be, Ne.symm ce, bc])
      rw [d.entry_symm e c, d.entry_symm e b, (d.entry_off _ _ ab).1, (d.entry_off _ _ ce).1,
        (d.entry_off _ _ ac).1, (d.entry_off _ _ be).1]
      exact det_flag _ _ _ _ h
    · apply d.split_four a b c e hn
      rw [(d.entry_off _ _ ac).1, (d.entry_off _ _ be).1, (d.entry_off _ _ ae).1,
        (d.entry_off _ _ bc).1]
      exact det_flag _ _ _ _ h

end Diagram

private lemma pair_of_det (a b p : Colour) (m : Bool) (hp : p ≠ (0,0))
    (h : det p (a + b) = if m then 1 else 0) :
    ({b,b+p} : Duo) = if m then ({a,a+p} : Duo)ᶜ else ({a,a+p} : Duo) := by
  revert a b p m; decide

end Chord

open Chord in
theorem tourLemma (h : Extension) : TourLemma := by
  intro V _ _ key mate marked cs inj flip diff hn hm marks hp
  let d : Diagram V := ⟨key, mate, inj, flip, diff⟩
  have test : passes ((cs.map d.idx).map fun i => d.ends i.val) = true := by
    rw [d.idx_pass]; exact hp
  obtain ⟨A, B, union, disj, card, bound, ker⟩ :=
    d.split_pass _ (d.idx_nodup cs hn hm) test
  obtain ⟨x, y, good⟩ := h d.T A B disj card bound d.alternating ker
  let inc := fun v => (d.incoming x v, d.incoming y v)
  let shift := fun v => (x (d.idx v), y (d.idx v))
  refine ⟨inc, fun v => inc v + shift v, ?_, ?_, ?_, ?_⟩
  · intro v e
    apply (good (d.idx v)).1
    exact add_left_cancel (show inc v + shift v = inc v + 0 from e.symm.trans (add_zero _).symm)
  · intro v
    have marked_idx : d.idx v ∈ A ∪ B ↔ marked v = true := by
      rw [union, List.mem_toFinset, List.mem_map, marks]
      change (∃ w ∈ cs, d.idx w = d.idx v) ↔ v ∈ cs ∨ d.mate v ∈ cs
      constructor
      · rintro ⟨w, hw, e⟩
        rcases (d.same_idx v w).mp e.symm with rfl | rfl
        · exact .inl hw
        · exact .inr hw
      · rintro (hv | hv)
        · exact ⟨v, hv, rfl⟩
        · exact ⟨d.mate v, hv, d.idx_mate v⟩
    have eq : shift (mate v) = shift v := by
      change shift (d.mate v) = shift v
      simp only [shift, d.idx_mate]
    change ({inc (mate v), inc (mate v) + shift (mate v)} : Duo) =
      if marked v then ({inc v, inc v + shift v} : Duo)ᶜ else ({inc v, inc v + shift v} : Duo)
    rw [eq]
    apply pair_of_det _ _ _ _ (good (d.idx v)).1
    have e := (good (d.idx v)).2
    simp only [d.reading, marked_idx] at e
    exact e
  · intro v w vw skip
    have adj (z : V) : d.key z ≤ d.key v ↔ d.key z < d.key w := by
      change key z ≤ key v ↔ key z < key w
      exact ⟨fun e => lt_of_le_of_lt e vw, fun e => le_of_not_gt fun f => skip z f e⟩
    exact Prod.ext (d.advance x v w (.inl adj)) (d.advance y v w (.inl adj))
  · intro v w last first
    exact Prod.ext (d.advance x v w (.inr ⟨last, first⟩)) (d.advance y v w (.inr ⟨last, first⟩))

end BF
