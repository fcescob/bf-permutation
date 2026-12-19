import BF.PathsWalk

/-! Read the marked paths from a successful bounded trace and lift the resulting
tour colouring to the two alternating edge types of every residual component. -/
namespace BF
namespace Arcs

variable {n : ℕ} (a : Arcs n)

private theorem unique_key : Function.Injective (fun v : a.Visit => a.key v) := by
  rintro ⟨⟨r,i⟩,hi⟩ ⟨⟨s,j⟩,hj⟩ e
  apply Subtype.ext
  change (r,i) = (s,j)
  cases r <;> cases s <;> simp [key, onTour, len] at hi hj e <;>
    first | refine Prod.ext rfl (Fin.ext ?_); change i.val = j.val | exfalso
  all_goals split_ifs at e <;> omega

private def tourCorners : List a.Visit :=
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt a.d.isLt⟩
  [⟨(false,z), Or.inl rfl⟩, ⟨(false,a.d), Or.inr le_rfl⟩,
   ⟨(true,a.f a.d), Or.inr le_rfl⟩, ⟨(true,z), Or.inl rfl⟩]

private theorem tourCorners_mem (v : a.Visit) : v ∈ a.tourCorners ↔ a.corner v = true := by
  rcases v with ⟨⟨_|_,i⟩,hi⟩ <;>
    simp [tourCorners, corner, len, Subtype.ext_iff, Fin.ext_iff, or_comm]

private theorem tourCorners_nodup : a.tourCorners.Nodup := by
  have hc : a.d.val ≠ 0 := by have := a.oddC; omega
  have hd : (a.f a.d).val ≠ 0 := by have := a.oddD; omega
  simp [tourCorners, Subtype.ext_iff, Fin.ext_iff, hc.symm, hd]

/-- A marked path has just one corner. Use that end as its representative. -/
private def heads (mate : a.Visit → a.Visit) :=
  a.tourCorners.filter fun v => !a.corner (mate v)

private theorem heads_mem (mate : a.Visit → a.Visit) (v : a.Visit) :
    v ∈ a.heads mate ↔ a.corner v = true ∧ a.corner (mate v) = false := by
  simp [heads, a.tourCorners_mem]

private theorem test_passes (fuel : ℕ) (ht : a.test fuel = true) (mate : a.Visit → a.Visit)
    (trace_eq : ∀ (v : a.Visit) w, a.corner v = true → a.trace fuel v = some w →
      w = (mate v).val) :
    passes ((a.heads mate).map fun v : a.Visit => (a.key v, a.key (mate v))) = true := by
  let eval (v : a.Visit) := (v.val, a.trace fuel v)
  let note (e : Slot n × Option (Slot n)) : Option (ℕ × ℕ) := do
    let u ← e.2
    if a.corner u then none else some (a.key e.1, a.key u)
  have tested : (a.tourCorners.map eval).all (fun e => e.2.isSome) = true ∧
      passes ((a.tourCorners.map eval).filterMap note) = true := Bool.and_eq_true_iff.mp ht
  have solved (v) (hv : v ∈ a.tourCorners) : a.trace fuel v = some (mate v).val := by
    have seen := List.all_eq_true.mp tested.1 (eval v) (List.mem_map_of_mem hv)
    change (a.trace fuel v).isSome = true at seen
    cases e : a.trace fuel v with
    | none => simp [e] at seen
    | some w => rw [trace_eq v w ((a.tourCorners_mem v).mp hv) e]
  have read (vs : List a.Visit) (hvs : ∀ v ∈ vs, a.trace fuel v = some (mate v).val) :
      (vs.map eval).filterMap note =
      (vs.filter fun v => !a.corner (mate v)).map fun v : a.Visit => (a.key v, a.key (mate v)) := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      have eq : eval v = (v.val, some (mate v).val) := by simp [eval, hvs v (by simp)]
      have tail := ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
      rw [List.map_cons, List.filterMap_cons, eq, tail, List.filter_cons]
      cases h : a.corner (mate v) <;> simp [note,h]
  unfold heads
  rw [← read a.tourCorners solved]
  exact tested.2

private theorem complement_card (s : Duo) (hs : s.card = 2) : sᶜ.card = 2 := by
  rw [Finset.card_compl, hs]
  simp [Colour, Bit]

end Arcs

/-- A successful chord certificate suffices for the residual two-colour pairs. -/
theorem Arcs.fill (h : TourLemma) {n : ℕ} (a : Arcs n) (fuel : ℕ) (ht : a.test fuel = true) :
    a.Filled := by
  obtain ⟨mate,hi,hn,trace_eq,lift⟩ := a.contractPaths
  let marked (v : a.Visit) := a.corner v != a.corner (mate v)
  have apart (v) (hv : v ∈ a.heads mate) : mate v ∉ a.heads mate := by
    intro hw
    have hc := ((a.heads_mem mate v).mp hv).2
    have hd := ((a.heads_mem mate (mate v)).mp hw).1
    exact Bool.false_ne_true (hc.symm.trans hd)
  have criterion (v) : marked v = true ↔ v ∈ a.heads mate ∨ mate v ∈ a.heads mate := by
    rw [a.heads_mem, a.heads_mem, hi v]
    unfold marked
    cases a.corner v <;> cases a.corner (mate v) <;> simp
  obtain ⟨inc,out,hneq,hmatch,hnext,hwrap⟩ :=
    h (fun v : a.Visit => a.key v) mate marked (a.heads mate) a.unique_key hi hn
      (a.tourCorners_nodup.filter _) apart criterion (a.test_passes fuel ht mate (trace_eq fuel))
  -- Prescribe the row pair. At a noncorner the incident residual edge is a
  -- spoke, so the double complement leaves the tour pair unchanged.
  let pair (v : a.Visit) : Duo := {inc v, out v}
  let d (v : a.Visit) := if a.corner v then (pair v)ᶜ else pair v
  have hd (v) : d v = d (mate v) := by
    have eq : pair (mate v) = if marked v then (pair v)ᶜ else pair v := hmatch v
    unfold d
    rw [eq]
    cases hv : a.corner v <;> cases hw : a.corner (mate v) <;> simp [marked,hv,hw]
  have hcard (v) : (d v).card = 2 := by
    have card : (pair v).card = 2 := Finset.card_pair (hneq v)
    unfold d
    split
    · exact Arcs.complement_card _ card
    · exact card
  obtain ⟨row,atVisit,card,hr,hs⟩ := lift d hd hcard
  refine ⟨inc,out,row,(fun v => (row v)ᶜ),hneq,hnext,hwrap,?_,?_,?_,?_⟩
  · intro v
    change (if a.corner v then row v else (row v)ᶜ) = (pair v)ᶜ
    rw [atVisit v]
    cases hv : a.corner v <;> simp [d,pair,hv]
  · intro v _; simp
  · exact fun v he => ⟨hr v he, card v⟩
  · intro v he
    exact ⟨congrArg (fun s : Duo => sᶜ) (hs v he), Arcs.complement_card _ (card v)⟩

end BF
