import BF.Core

/-! Alternating walks in the residual graph. A dart specifies the next edge type;
`true` is a row edge. Missing edges fix their darts and occur exactly at visits. -/
namespace BF.Arcs

variable {n : ℕ} (a : Arcs n)

private def neighbour (i : ℕ) := if i % 2 = 0 then i+1 else i-1

private theorem step_at (r : Bool) (i : Fin n) (h : neighbour i.val < n) :
    step (r,i) = (r, ⟨neighbour i.val, h⟩) := dite_eq_left h

private theorem row_step (v : Slot n) (h : v.2.val ≤ a.len v.1) :
    step v ≠ v ∧ (step v).2.val ≤ a.len (step v).1 ∧ step (step v) = v := by
  rcases v with ⟨r,i⟩
  change i.val ≤ a.len r at h
  have odd : a.len r % 2 = 1 := by cases r; exact a.oddC; exact a.oddD
  have lt : a.len r < n := by cases r; exact a.d.isLt; exact (a.f a.d).isLt
  have le : neighbour i.val ≤ a.len r := by unfold neighbour; split <;> omega
  have ne : neighbour i.val ≠ i.val := by unfold neighbour; split <;> omega
  have rev : neighbour (neighbour i.val) = i.val := by
    unfold neighbour
    split_ifs <;> omega
  rw [step_at r i (lt_of_le_of_lt le lt)]
  refine ⟨fun e => ne (congrArg (fun x : Slot n => x.2.val) e), le, ?_⟩
  rw [step_at _ _ (show neighbour (neighbour i.val) < n by rw [rev]; exact i.isLt)]
  exact Prod.ext rfl (Fin.ext rev)

private theorem spoke_twice (v : Slot n) : a.spoke (a.spoke v) = v := by
  rcases v with ⟨_|_,i⟩ <;> simp [spoke]

private theorem spoke_corner (v : Slot n) : a.corner (a.spoke v) = a.corner v := by
  have pair (i : Fin n) : a.corner (true, a.f i) = a.corner (false, i) := by
    have hz : (a.f i).val = 0 ↔ i.val = 0 := by
      refine ⟨fun h => ?_, a.zero i⟩
      let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      exact congrArg Fin.val (a.f.injective (show a.f i = a.f z from
        Fin.ext (h.trans (a.zero z rfl).symm)))
    have hd : (a.f i).val = (a.f a.d).val ↔ i.val = a.d.val := by
      simp only [← Fin.ext_iff, EmbeddingLike.apply_eq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    simp [corner, len, hz, hd]
  rcases v with ⟨_|_,i⟩
  · exact pair i
  · simpa [spoke] using (pair (a.f.symm i)).symm

private abbrev Dart (n : ℕ) := Slot n × Bool

private def turn (x : Dart n) : Dart n := (x.1, !x.2)

private theorem turn_inv : Function.Involutive (turn (n := n)) := by
  intro x; simp [turn]

private theorem turn_ne (x : Dart n) : turn x ≠ x := by
  rcases x with ⟨v,_|_⟩ <;> simp [turn]

private def along (x : Dart n) : Dart n :=
  if x.2 then
    if x.1.2.val ≤ a.len x.1.1 then (step x.1, true) else x
  else if a.corner x.1 then x else (a.spoke x.1, false)

private theorem along_row (v : Slot n) (h : v.2.val ≤ a.len v.1) :
    a.along (v,true) = (step v,true) ∧ a.along (v,true) ≠ (v,true) := by
  simp [along, h, (a.row_step v h).1]

private theorem along_spoke (v : Slot n) (h : a.corner v = false) :
    a.along (v,false) = (a.spoke v,false) ∧ a.along (v,false) ≠ (v,false) := by
  have ne : a.spoke v ≠ v := by rcases v with ⟨_|_,i⟩ <;> simp [spoke]
  simp [along, h, ne]

private theorem along_inv : Function.Involutive a.along := by
  rintro ⟨v,_|_⟩
  · by_cases h : a.corner v = true <;> simp [along, h, a.spoke_corner, a.spoke_twice]
  · by_cases h : v.2.val ≤ a.len v.1
    · obtain ⟨_,le,rev⟩ := a.row_step v h
      simp [along, h, le, rev]
    · simp [along, h]

private def port (v : a.Visit) : Dart n := (v.val, !a.corner v.val)

private theorem port_fixed (v : a.Visit) : a.along (a.port v) = a.port v := by
  by_cases hc : a.corner v = true
  · simp [port, hc, along]
  · have ht := v.property
    unfold onTour at ht
    simp [corner] at hc
    have h : ¬ v.val.2.val ≤ a.len v.val.1 := by omega
    simp [port, corner, hc, along, h]

private theorem fixed_port (x : Dart n) (h : a.along x = x) : ∃ v : a.Visit, x = a.port v := by
  rcases x with ⟨v,_|_⟩
  · cases hc : a.corner v with
    | false => exact ((a.along_spoke v hc).2 h).elim
    | true =>
      have ht : a.onTour v := by simp [corner] at hc; unfold onTour; omega
      exact ⟨⟨v,ht⟩, by simp [port,hc]⟩
  · by_cases he : v.2.val ≤ a.len v.1
    · exact ((a.along_row v he).2 h).elim
    · have ht : a.onTour v := Or.inr (by omega)
      have hc : a.corner v = false := by simp [corner]; omega
      exact ⟨⟨v,ht⟩, by simp [port,hc]⟩

/-- Cross an existing edge, then switch to the other type. -/
private inductive Walk (a : Arcs n) : ℕ → Dart n → Dart n → Prop
  | nil (x) : Walk a 0 x x
  | cons {k x y} : a.along x ≠ x → Walk a k (turn (a.along x)) y → Walk a (k+1) x y

private theorem snoc {k x y} (p : a.Walk k x y) (hy : a.along y ≠ y) :
    a.Walk (k+1) x (turn (a.along y)) := by
  induction p with
  | nil => exact .cons hy (.nil _)
  | cons h _ ih => exact .cons h (ih hy)

private theorem backwards {k x y} (p : a.Walk k x y) : a.Walk k (turn y) (turn x) := by
  induction p with
  | nil => exact .nil _
  | @cons k x y h p ih =>
    rw [turn_inv _] at ih
    have ne : a.along (a.along x) ≠ a.along x := by rw [a.along_inv x]; exact h.symm
    simpa only [a.along_inv x] using a.snoc ih ne

/-- A return to the opposite dart would have a fixed turn or a fixed edge
at the midpoint. The two alternatives shorten into one another. -/
private theorem no_return (k : ℕ) :
    (∀ x y, a.Walk k x y → y ≠ turn x) ∧
    (∀ x y, a.Walk k x y → a.along x ≠ x → y ≠ a.along x) := by
  induction k with
  | zero =>
    constructor
    · intro x y p; cases p; exact (turn_ne x).symm
    · intro x y p; cases p; exact Ne.symm
  | succ k ih =>
    constructor
    · intro x y p eq
      subst y
      cases p with
      | cons h q =>
        have q' := a.backwards q
        rw [turn_inv _, turn_inv _] at q'
        exact ih.2 _ _ q' h rfl
    · intro x y p _ eq
      cases p with
      | cons h q => exact ih.1 _ _ q (by rw [turn_inv _]; exact eq)

private theorem terminal_unique {k l x y z} (p : a.Walk k x y) (q : a.Walk l x z)
    (hy : a.along y = y) (hz : a.along z = z) : y = z := by
  induction p generalizing l with
  | nil =>
    cases q with
    | nil => rfl
    | cons h _ => exact (h hy).elim
  | cons h _ ih =>
    cases q with
    | nil => exact (h hz).elim
    | cons _ q => exact ih q hy

private def endsAt (x : Dart n) (v : a.Visit) := ∃ k, a.Walk k x (a.port v)

private theorem end_unique {x : Dart n} {v w : a.Visit} (p : a.endsAt x v) (q : a.endsAt x w) :
    v = w := by
  obtain ⟨_,p⟩ := p
  obtain ⟨_,q⟩ := q
  exact Subtype.ext (congrArg Prod.fst (a.terminal_unique p q (a.port_fixed v) (a.port_fixed w)))

/-- Nonterminating darts are closed under the injective successor. By finiteness
they all have predecessors, so none can start at a missing edge. -/
private theorem end_exists (v : a.Visit) : ∃ w, a.endsAt (turn (a.port v)) w := by
  let bad (x : Dart n) := ¬ ∃ w, a.endsAt x w
  have move (x) (hx : bad x) : a.along x ≠ x := by
    intro eq
    obtain ⟨w,rfl⟩ := a.fixed_port x eq
    exact hx ⟨w,0,.nil _⟩
  have next (x) (hx : bad x) : bad (turn (a.along x)) := by
    rintro ⟨w,k,p⟩
    exact hx ⟨w,k+1,.cons (move x hx) p⟩
  let f : Subtype bad → Subtype bad := fun x => ⟨_,next x.val x.property⟩
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext (a.along_inv.injective (turn_inv.injective (congrArg Subtype.val e)))
  by_contra hb
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨_,hb⟩
  have ex : a.along x.val = a.port v := turn_inv.injective (congrArg Subtype.val hx)
  have xv := a.along_inv.injective (ex.trans (a.port_fixed v).symm)
  exact move x.val x.property (ex.trans xv.symm)

private theorem pairing : ∃ mate : a.Visit → a.Visit,
    Function.Involutive mate ∧ (∀ v, mate v ≠ v) ∧
    ∀ v, a.endsAt (turn (a.port v)) (mate v) := by
  choose mate hm using a.end_exists
  refine ⟨mate, ?_, ?_, hm⟩
  · intro v
    obtain ⟨k,p⟩ := hm v
    have q := a.backwards p
    rw [turn_inv _] at q
    exact a.end_unique (hm (mate v)) ⟨k,q⟩
  · intro v hv
    obtain ⟨k,p⟩ := hm v
    rw [hv] at p
    exact (a.no_return k).1 _ _ p (turn_inv _).symm

private theorem traced_walk (fuel : ℕ) (v w : Slot n) (hv : v.2.val ≤ a.len v.1)
    (ht : a.trace fuel v = some w) : a.onTour w ∧ ∃ k, a.Walk k (v,true) (w,!a.corner w) := by
  induction fuel generalizing v with
  | zero => simp [trace] at ht
  | succ fuel ih =>
    obtain ⟨er,nr⟩ := a.along_row v hv
    simp only [trace] at ht
    cases hc : a.corner (step v) with
    | true =>
      simp only [hc, ite_true, Option.some.injEq] at ht
      subst w
      have htour : a.onTour (step v) := by simp [corner] at hc; unfold onTour; omega
      refine ⟨htour,1,.cons nr ?_⟩
      rw [er,hc]
      exact .nil _
    | false =>
      obtain ⟨es,ns⟩ := a.along_spoke (step v) hc
      simp only [hc, Bool.false_eq_true, ite_false] at ht
      have tail : a.onTour w ∧ ∃ k, a.Walk k (a.spoke (step v),true) (w,!a.corner w) := by
        split at ht
        · have e := Option.some.inj ht
          subst w
          rw [a.spoke_corner, hc]
          exact ⟨Or.inr (by omega),0,.nil _⟩
        · exact ih _ (by omega) ht
      obtain ⟨hw,k,p⟩ := tail
      refine ⟨hw,k+2,.cons nr ?_⟩
      rw [er]
      refine Walk.cons (x := (step v,false)) ns ?_
      rw [es]
      exact p

/-- The set of reachable ends does not depend on which vertex of a component
is used. Detached circuits have the empty set and may use a default pair. -/
private def ends (v : Slot n) (w : a.Visit) := ∃ b, a.endsAt (v,b) w

private theorem ends_iff (x : Dart n) (w : a.Visit) :
    a.ends x.1 w ↔ a.endsAt x w ∨ a.endsAt (turn x) w := by
  rcases x with ⟨v,_|_⟩ <;> simp [ends,turn,Bool.exists_bool,or_comm]

private theorem advance (x : Dart n) (hx : a.along x ≠ x) (w : a.Visit) :
    a.endsAt x w ↔ a.endsAt (turn (a.along x)) w := by
  constructor
  · rintro ⟨k,p⟩
    have hw := a.port_fixed w
    unfold endsAt
    generalize a.port w = y at p hw ⊢
    cases p with
    | nil => exact (hx hw).elim
    | cons _ q => exact ⟨_,q⟩
  · rintro ⟨k,p⟩
    exact ⟨k+1,.cons hx p⟩

private theorem along_ends (x : Dart n) : a.ends x.1 = a.ends (a.along x).1 := by
  funext w
  apply propext
  by_cases h : a.along x = x
  · rw [h]
  · have h' : a.along (a.along x) ≠ a.along x := by rw [a.along_inv x]; exact Ne.symm h
    rw [a.ends_iff x, a.ends_iff (a.along x), a.advance x h, a.advance _ h',
      a.along_inv x, or_comm]

/-- Contract the residual paths, retaining both the traced endpoints and the
extension property for any prescription that is constant across paired ends. -/
theorem contractPaths : ∃ mate : a.Visit → a.Visit,
    Function.Involutive mate ∧ (∀ v, mate v ≠ v) ∧
    (∀ fuel (v : a.Visit) w, a.corner v = true → a.trace fuel v = some w →
      w = (mate v).val) ∧
    (∀ d : a.Visit → Duo, (∀ v, d v = d (mate v)) → (∀ v, (d v).card = 2) →
      ∃ row : Slot n → Duo, (∀ v : a.Visit, row v = d v) ∧ (∀ v, (row v).card = 2) ∧
        (∀ v, v.2.val ≤ a.len v.1 → row v = row (step v)) ∧
        (∀ v, a.corner v = false → row v = row (a.spoke v))) := by
  classical
  obtain ⟨mate,hi,hn,hm⟩ := a.pairing
  refine ⟨mate,hi,hn,?_,?_⟩
  · intro fuel v w hc ht
    have hv : v.val.2.val ≤ a.len v.val.1 := by simp [corner] at hc; omega
    obtain ⟨hw,k,p⟩ := a.traced_walk fuel v w hv ht
    obtain ⟨l,q⟩ := hm v
    have eq : turn (a.port v) = (v.val,true) := by simp [turn,port,hc]
    rw [eq] at q
    exact congrArg Prod.fst (a.terminal_unique p q (a.port_fixed ⟨w,hw⟩) (a.port_fixed _))
  · intro d hd hcard
    let v₀ : a.Visit := ⟨(false,a.d), Or.inr (by simp [len])⟩
    let pick (s : a.Visit → Prop) := if h : ∃ w, s w then d h.choose else d v₀
    let row (v : Slot n) := pick (a.ends v)
    refine ⟨row, ?_, ?_, ?_, ?_⟩
    · intro v
      have ex : ∃ w, a.ends v.val w := ⟨v,_,0,.nil (a.port v)⟩
      change pick (a.ends v.val) = d v
      unfold pick
      rw [dite_eq_left ex]
      rcases (a.ends_iff (a.port v) ex.choose).mp ex.choose_spec with p|p
      · rw [a.end_unique p (show a.endsAt (a.port v) v from ⟨0,.nil _⟩)]
      · rw [a.end_unique p (hm v), ← hd v]
    · intro v
      unfold row pick
      split <;> apply hcard
    · intro v hv
      have e := a.along_ends (v,true)
      rw [(a.along_row v hv).1] at e
      exact congrArg pick e
    · intro v hv
      have e := a.along_ends (v,false)
      rw [(a.along_spoke v hv).1] at e
      exact congrArg pick e

end BF.Arcs
