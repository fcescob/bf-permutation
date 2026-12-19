import BF.Window

/-! Enumerate the comparisons used by a single failed corner test. A contact has
   either a known rank in the window or a port naming an exterior neighbour. -/
namespace BF
namespace Exterior

abbrev Edges := List (Port × Port)
abbrev Rule := List Edges

def Good (q : Port → ℕ) (es : Edges) : Prop := ∀ p r, (p,r) ∈ es → q p < q r

variable {k a d : ℕ} {g : Profile} {q : Port → ℕ}

/-- The window rank, clipped to `k` on exterior ports. -/
def locate (k : ℕ) (g : Profile) (p : Port) : ℕ :=
  ((List.range k).find? fun y => unitAt (g p.1 y) p.2).getD k

theorem locate_eq (h : Local k g q) {p : Port} (hp : p.1 < k) :
    locate k g p = min (q p) k := by
  unfold locate
  cases e : (List.range k).find? (fun y => unitAt (g p.1 y) p.2) with
  | none =>
    have ge : k ≤ q p := by
      by_contra! hlt
      exact (List.find?_eq_none.mp e (q p) (List.mem_range.mpr hlt))
        ((h.known p hp _ hlt).mp rfl)
    exact (min_eq_right ge).symm
  | some y =>
    have hy := List.mem_range.mp (List.mem_of_find?_eq_some e)
    have hit := List.find?_some e
    rw [(h.known p hp y hy).mpr hit, min_eq_left hy.le]
    rfl

private def ordered : List Port → Edges
  | [] => []
  | p :: ps => ps.map (p, ·) ++ ordered ps

private theorem ordered_spec {ys : List Port}
    (sorted : ys.Pairwise (fun p r => q p ≤ q r)) (p r : Port) :
    ((p,r) ∈ ordered ys → p ∈ ys ∧ r ∈ ys ∧ q p ≤ q r) ∧
    (p ∈ ys → r ∈ ys → q p < q r → (p,r) ∈ ordered ys) := by
  induction ys with
  | nil => simp [ordered]
  | cons y ys ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨inc,mem⟩ := ih tail
    simp only [ordered, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_cons]
    constructor
    · rintro (⟨z,hz,rfl,rfl⟩ | he)
      · exact ⟨.inl rfl, .inr hz, le _ hz⟩
      · obtain ⟨hp,hr,lt⟩ := inc he
        exact ⟨.inr hp, .inr hr, lt⟩
    · rintro (rfl | hp) (rfl | hr) lt
      · exact (lt_irrefl _ lt).elim
      · exact .inl ⟨_,hr,rfl,rfl⟩
      · exact (lt.not_ge (le _ hp)).elim
      · exact .inr (mem hp hr lt)

private def untied (k : ℕ) (g : Profile) (xs : List Port) : Bool :=
  (ordered xs).all fun e => !tieOK k g e.1 e.2

private theorem untied_iff (xs : List Port) :
    untied k g xs = true ↔ xs.Pairwise (fun p r => tieOK k g p r = false) := by
  induction xs with
  | nil => simp [untied, ordered]
  | cons p ps ih =>
    unfold untied at *
    simp only [ordered, List.all_append, Bool.and_eq_true, List.all_map, ih,
      List.pairwise_cons, List.all_eq_true, Function.comp_apply, Bool.not_eq_true']

private theorem untied_perm {xs ys : List Port} (hp : ys.Perm xs)
    (hx : untied k g xs = true) : untied k g ys = true := by
  rw [untied_iff] at hx ⊢
  have symm : ∀ {p r : Port}, tieOK k g p r = false → tieOK k g r p = false := by
    rintro ⟨x, b⟩ ⟨y, c⟩
    cases b <;> cases c <;> simp [tieOK] <;> exact Ne.symm
  exact (hp.pairwise_iff symm).mpr hx

/-- For each linear order, drop any subset of comparisons which could be ties.
    Keeping even inconsistent choices is safe: we need only include the real one. -/
private def orders (k : ℕ) (g : Profile) (xs : List Port) : Rule :=
  if untied k g xs then xs.permutations'.map ordered else
  xs.permutations'.flatMap fun ys =>
    let es := ordered ys
    let ties := es.filter fun e => tieOK k g e.1 e.2
    ties.sublists.map fun drop => es.filter fun e => !drop.contains e

private theorem orders_sound (h : Local k g q) {xs : List Port}
    (hx : ∀ p ∈ xs, p.1 < k ∧ k ≤ q p) :
    ∃ es ∈ orders k g xs, ∀ p r, (p,r) ∈ es ↔ p ∈ xs ∧ r ∈ xs ∧ q p < q r := by
  let le := fun p r => decide (q p ≤ q r)
  let ys := xs.mergeSort le
  have perm : ys.Perm xs := List.mergeSort_perm xs le
  have sorted : ys.Pairwise (fun p r => le p r = true) := by
    apply List.pairwise_mergeSort
    · simp only [le, decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact fun _ _ => le_total _ _
  simp only [le, decide_eq_true_eq] at sorted
  let es := ordered ys
  let ties := es.filter fun e => tieOK k g e.1 e.2
  let drop := ties.filter fun e => q e.1 == q e.2
  refine ⟨es.filter (fun e => !drop.contains e), ?_, ?_⟩
  · unfold orders
    split
    · rename_i ht
      have noTies := List.all_eq_true.mp (untied_perm perm ht)
      have empty : drop = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨hm,hb⟩ := List.mem_filter.mp (List.mem_filter.mp he).1
        have hn := noTies e hm
        simp [hb] at hn
      exact List.mem_map.mpr ⟨ys, List.mem_permutations'.mpr perm, by simp [empty, es]⟩
    · exact List.mem_flatMap.mpr ⟨ys, List.mem_permutations'.mpr perm,
        List.mem_map.mpr ⟨drop, List.mem_sublists.mpr List.filter_sublist, rfl⟩⟩
  intro p r
  obtain ⟨inc,mem⟩ := ordered_spec sorted p r
  simp only [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨he, hn⟩
    obtain ⟨hp,hr,le⟩ := inc he
    have px := perm.mem_iff.mp hp
    have rx := perm.mem_iff.mp hr
    refine ⟨px, rx, lt_of_le_of_ne le ?_⟩
    intro eq
    apply hn
    simp only [drop, ties, List.mem_filter, beq_iff_eq]
    exact ⟨⟨he, h.tie p r (hx p px).1 (hx r rx).1 (hx p px).2 eq⟩, eq⟩
  · rintro ⟨px,rx,lt⟩
    have hp := perm.mem_iff.mpr px
    have hr := perm.mem_iff.mpr rx
    refine ⟨mem hp hr lt, ?_⟩
    intro hd
    exact lt.ne (beq_iff_eq.mp (List.mem_filter.mp hd).2)

private def shift (a : ℕ) (p : Port) : Port := (a+p.1, p.2)

private def contacts (a : ℕ) : End → List Port
  | .C p => [shift a p]
  | _ => []

private def ports (a : ℕ) (ms : List (End × End)) : List Port :=
  ms.flatMap fun e => contacts a e.1 ++ contacts a e.2

private def exterior (k : ℕ) (g : Profile) (ps : List Port) : List Port :=
  ps.filter fun p => locate k g p == k

/-- Only comparisons between two exterior ports require the guessed order. -/
private def compareAt (k : ℕ) (g : Profile) (a : ℕ) (xs : List Port) (es : Edges)
    (p r : Port) : Bool :=
  if xs.contains (shift a p) && xs.contains (shift a r) then
    es.contains (shift a p, shift a r)
  else rotLT (locate k g) a p r

private theorem compareAt_eq (h : Local k g q) (ha : a < k) {ps : List Port}
    (valid : ∀ p ∈ ps, p.1 < k) {es : Edges}
    (ord : ∀ p r, (p,r) ∈ es ↔ p ∈ exterior k g ps ∧ r ∈ exterior k g ps ∧ q p < q r)
    {p r : Port} (hp : shift a p ∈ ps) (hr : shift a r ∈ ps) :
    compareAt k g a (exterior k g ps) es p r = rotLT q a p r := by
  have lp := locate_eq h (valid _ hp)
  have lr := locate_eq h (valid _ hr)
  unfold compareAt
  have rb (v : Port → ℕ) (u : Port) : rebased v a u = v (shift a u) := rfl
  simp only [Bool.and_eq_true, List.contains_iff_mem, rotLT, rb]
  split
  · rename_i hpr
    have kp : k ≤ q (shift a p) := by
      have := beq_iff_eq.mp (List.mem_filter.mp hpr.1).2
      omega
    have kr : k ≤ q (shift a r) := by
      have := beq_iff_eq.mp (List.mem_filter.mp hpr.2).2
      omega
    apply Bool.eq_iff_iff.mpr
    simp [show ¬ q (shift a p) < a by omega, show ¬ q (shift a r) < a by omega,
      ord, hpr.1, hpr.2]
  · rename_i hpr
    simp only [exterior, List.mem_filter, hp, hr, true_and, beq_iff_eq, lp, lr] at hpr
    simp only [lp, lr, show min (q (shift a p)) k < a ↔ q (shift a p) < a by omega,
      show min (q (shift a r)) k < a ↔ q (shift a r) < a by omega,
      show min (q (shift a p)) k < min (q (shift a r)) k ↔
        q (shift a p) < q (shift a r) by omega,
      show a ≤ min (q (shift a p)) k ↔ a ≤ q (shift a p) by omega]

private theorem wins_eq {lt₁ lt₂ : End → End → Bool} {ms : List (End × End)}
    (P : End → Prop) (h : ∀ x y, P x → P y → lt₁ x y = lt₂ x y)
    (hm : ∀ e ∈ ms, P e.1 ∧ P e.2) : wins lt₁ ms = wins lt₂ ms := by
  have cr : ∀ e ∈ ms, ∀ f ∈ ms, crosses lt₁ e f = crosses lt₂ e f := by
    intro e he f hf
    obtain ⟨e₁,e₂⟩ := hm e he
    obtain ⟨f₁,f₂⟩ := hm f hf
    simp only [crosses, h _ _ e₁ f₁, h _ _ f₁ e₂, h _ _ e₂ f₁, h _ _ f₁ e₁,
      h _ _ e₁ f₂, h _ _ f₂ e₂, h _ _ e₂ f₂, h _ _ f₂ e₁]
  unfold wins
  split <;> first | rfl | simp (disch := simp) only [cr]

/-- One disjunction of sets of necessary strict comparisons. -/
def rule (k : ℕ) (g : Profile) (a d : ℕ) : Rule :=
  let t := interval g a
  match marks t d with
  | none => [[]]
  | some ms =>
    let ps := ports a ms
    if ps.all (fun p => p.1 < k) then
      let xs := exterior k g ps
      (orders k g xs).filter fun es =>
        !wins (earlier t (forward (t 0 d)) (compareAt k g a xs es)) ms
    else [[]]

theorem rule_sound (h : Local k g q) (had : a+d < k) (hd : d ∈ [1,3,5,7]) :
    ∃ es ∈ rule k g a d, Good q es := by
  have trivialRule : ∃ es ∈ ([[]] : Rule), Good q es := by simp [Good]
  have fail := h.fails a d had hd
  unfold trial at fail
  unfold rule
  dsimp only
  cases em : marks (interval g a) d with
  | none => exact trivialRule
  | some ms =>
    rw [em] at fail
    dsimp only at fail ⊢
    split
    · rename_i valid
      have vp := List.all_eq_true.mp valid
      simp only [decide_eq_true_eq] at vp
      have hx : ∀ p ∈ exterior k g (ports a ms), p.1 < k ∧ k ≤ q p := by
        intro p hp
        obtain ⟨hp',he⟩ := List.mem_filter.mp hp
        have lt := vp p hp'
        have := beq_iff_eq.mp he
        have := locate_eq h lt
        exact ⟨lt, by omega⟩
      obtain ⟨es,he,ord⟩ := orders_sound h hx
      refine ⟨es, List.mem_filter.mpr ⟨he, ?_⟩, fun p r hr => ((ord p r).mp hr).2.2⟩
      rw [Bool.not_eq_true']
      rw [← fail]
      apply wins_eq (fun x => ∀ p ∈ contacts a x, p ∈ ports a ms)
      · intro x y hx hy
        cases x <;> cases y <;> try rfl
        exact compareAt_eq h (by omega) vp ord (hy _ (by simp [contacts])) (hx _ (by simp [contacts]))
      · intro e he
        exact ⟨fun p hp => List.mem_flatMap.mpr ⟨e, he, List.mem_append_left _ hp⟩,
          fun p hp => List.mem_flatMap.mpr ⟨e, he, List.mem_append_right _ hp⟩⟩
    · exact trivialRule

end Exterior
end BF
