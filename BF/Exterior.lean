import BF.ExteriorOrders

/-! Combine the corner tests using a single exterior order. The relation learned
    here need not be complete. Its only invariant is that each edge is true of
    any real order on which all the tests fail. -/
namespace BF
namespace Exterior

variable {k n : ℕ} {g : Profile} {q : Port → ℕ} {es : Edges}

private def compatible (known choice : Edges) : Bool :=
  choice.all fun e => !known.contains e.swap

private theorem compatible_of_good (hk : Good q es) {choice : Edges} (hc : Good q choice) :
    compatible es choice = true := by
  apply List.all_eq_true.mpr
  rintro ⟨p,r⟩ h
  simp only [Prod.swap, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  exact fun e => (hc p r h).not_ge (hk r p e).le

/-- Keep only orders not contradicting earlier conclusions. Learn all edges
    common to the remaining alternatives, rejecting an empty disjunction. -/
private def learn (state : Option Edges) (choices : Rule) : Option Edges :=
  match state with
  | none => none
  | some known =>
    match choices.filter (compatible known) with
    | [] => none
    | c :: cs =>
      let common := c.filter fun e => cs.all (fun s => s.contains e)
      some (common ∪ known)

private def Consistent (q : Port → ℕ) (state : Option Edges) : Prop :=
  ∃ known, state = some known ∧ Good q known

private theorem learn_sound {state : Option Edges} (hs : Consistent q state)
    {choices : Rule} (hc : ∃ c ∈ choices, Good q c) : Consistent q (learn state choices) := by
  obtain ⟨known,rfl,hk⟩ := hs
  obtain ⟨choice,hc,hg⟩ := hc
  have hm := List.mem_filter.mpr ⟨hc, compatible_of_good hk hg⟩
  dsimp only [learn]
  cases e : choices.filter (compatible known) with
  | nil => simp [e] at hm
  | cons c cs =>
    rw [e, List.mem_cons] at hm
    refine ⟨_, rfl, ?_⟩
    intro p r h
    rcases List.mem_union_iff.mp h with h | h
    · obtain ⟨h₁,h₂⟩ := List.mem_filter.mp h
      apply hg p r
      rcases hm with rfl | hm
      · exact h₁
      · exact List.contains_iff_mem.mp (List.all_eq_true.mp h₂ choice hm)
    · exact hk p r h

/-- Warshall's update at the pivot `v`. -/
private def through (es : Edges) (v : Port) : Edges :=
  let lower := (es.filter fun e => e.2 == v).map Prod.fst
  if lower.isEmpty then es else
  let upper := (es.filter fun e => e.1 == v).map Prod.snd
  (lower ×ˢ upper) ∪ es

private theorem through_sound (h : Good q es) (v : Port) : Good q (through es v) := by
  unfold through
  dsimp only
  split
  · exact h
  intro p r he
  rcases List.mem_union_iff.mp he with he | he
  · obtain ⟨hp,hr⟩ := List.mem_product.mp he
    obtain ⟨⟨p',v'⟩,hl,rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨v'',r'⟩,hu,rfl⟩ := List.mem_map.mp hr
    simp only [List.mem_filter, beq_iff_eq] at hl hu
    exact lt_trans (h p' v (hl.2 ▸ hl.1)) (h v r' (hu.2 ▸ hu.1))
  · exact h p r he

private def close (k : ℕ) (es : Edges) : Edges :=
  let pivots := (List.range k).flatMap fun x => [(x,false), (x,true)]
  pivots.foldl through es

private theorem close_sound (h : Good q es) : Good q (close k es) :=
  List.foldlRecOn (motive := Good q) _ through h fun _ hs v _ => through_sound hs v

private def propagate (k : ℕ) (rules : List Rule) : ℕ → Edges → Option Edges
  | 0, known => some known
  | fuel+1, known =>
    match rules.foldl learn (some known) with
    | none => none
    | some more =>
      if more.length == known.length then some known else
      let next := close k more
      if next.any (fun e => e.1 == e.2) then none else propagate k rules fuel next

private theorem propagate_sound {rules : List Rule}
    (hr : ∀ c ∈ rules, ∃ s ∈ c, Good q s) (fuel : ℕ) (h : Good q es) :
    Consistent q (propagate k rules fuel es) := by
  induction fuel generalizing es with
  | zero => exact ⟨es,rfl,h⟩
  | succ fuel ih =>
    have start : Consistent q (some es) := ⟨es,rfl,h⟩
    have step := List.foldlRecOn (motive := Consistent q) rules learn start
      (fun _ hs c hc => learn_sound hs (hr c hc))
    obtain ⟨more,e,hg⟩ := step
    rw [propagate, e]
    dsimp only
    split
    · exact start
    have hc : Good q (close k more) := close_sound hg
    split
    · rename_i cycle
      obtain ⟨⟨p,r⟩,he,eq⟩ := List.any_eq_true.mp cycle
      exact ((hc p r he).ne (congrArg q (beq_iff_eq.mp eq))).elim
    · exact ih hc

/-- Use tests in the first `n` names but fix known ranks from all `k` names.
    A growing pass adds at least one of the `(2*k)^2` possible comparisons. -/
def solve (k : ℕ) (g : Profile) (n : ℕ) : Option Edges :=
  let rules := [1,3,5,7].flatMap fun d => (List.range (n-d)).map fun a => rule k g a d
  propagate k rules ((2*k)^2+1) []

theorem solve_sound (h : Local k g q) (hn : n ≤ k) :
    ∃ es, solve k g n = some es ∧ Good q es := by
  apply propagate_sound
  · intro c hc
    obtain ⟨d,hd,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    have := List.mem_range.mp ha
    exact rule_sound h (by omega) hd
  · simp [Good]

def provesLt (k : ℕ) (g : Profile) (es : Edges) (p r : Port) : Bool :=
  locate k g p < locate k g r || es.contains (p,r)

theorem provesLt_sound (h : Local k g q) (he : Good q es) {p r : Port}
    (hp : p.1 < k) (hr : r.1 < k) (hlt : provesLt k g es p r = true) : q p < q r := by
  simp only [provesLt, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    locate_eq h hp, locate_eq h hr] at hlt
  rcases hlt with hlt | hlt
  · omega
  · exact he p r hlt

end Exterior
open Exterior

namespace Cert

/-- Six bits per selected interval: start plus one in the low four,
    then the index of the length in `[1,3,5,7]`. Zero terminates the list. -/
private def selected (k : ℕ) (g : Profile) : ℕ → ℕ → List Rule
  | 0, _ => []
  | fuel+1, hint =>
    if hint == 0 then [] else
    let a := hint % 16 - 1
    let d := 2 * (hint / 16 % 4) + 1
    if a+d < k then rule k g a d :: selected k g fuel (hint / 64) else []

private theorem selected_sound {k : ℕ} {g : Profile} {q : Port → ℕ} (h : Local k g q)
    (fuel hint : ℕ) : ∀ c ∈ selected k g fuel hint, ∃ s ∈ c, Good q s := by
  induction fuel generalizing hint with
  | zero => simp [selected]
  | succ fuel ih =>
    rw [selected]
    dsimp only
    split
    · simp
    split
    · rename_i had
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact rule_sound h had (by simp; omega)
      · exact ih _ c hc
    · simp

/-- A hint selects tests, not assumptions: any detected contradiction is genuine. -/
def blocked (k : ℕ) (g : Profile) (hint : ℕ) : Bool :=
  (propagate k (selected k g 32 hint) ((2*k)^2+1) []).isNone

theorem blocked_sound {k : ℕ} {g : Profile} {q : Port → ℕ} {hint : ℕ}
    (h : Local k g q) (hb : blocked k g hint = true) : False := by
  obtain ⟨es,e,_⟩ := propagate_sound (k := k) (selected_sound h 32 hint)
    ((2*k)^2+1) (es := []) (by simp [Good])
  simp [blocked, e] at hb

end Cert

/-- At the first quadruple, infer `A < B < Y` by combining its short tests. -/
def advances (k : ℕ) (g : Profile) : Bool :=
  let s := forward (g 0 1)
  if k < 4 then false else
  match solve k g 4 with
  | none => false
  | some es =>
    forward (g 1 2) == s && 4 ≤ locate k g (0,s) &&
      provesLt k g es (0,s) (3,!s) && provesLt k g es (3,!s) (2,s)

theorem advances_sound {k : ℕ} {g : Profile} {q : Port → ℕ}
    (h : Local k g q) (ha : advances k g = true) : Progress g q := by
  unfold advances at ha
  dsimp only at ha
  split at ha
  · contradiction
  rename_i hk
  obtain ⟨es,e,he⟩ := solve_sound h (Nat.le_of_not_gt hk)
  rw [e] at ha
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨dir,first⟩,ab⟩,by'⟩ := ha
  refine ⟨dir, ?_, provesLt_sound h he (by dsimp; omega) (by dsimp; omega) ab,
    provesLt_sound h he (by dsimp; omega) (by dsimp; omega) by'⟩
  rw [locate_eq h (by dsimp; omega)] at first
  exact (le_min_iff.mp first).1

end BF
