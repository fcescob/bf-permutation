import BF.Core

/-! Lift a filled tour to six perfect matchings, and handle even rims directly. -/
namespace BF

private def Hits (x y z : Finset (Fin 6)) : Prop := ∀ j : Fin 6,
  (if j ∈ x then 1 else 0) + (if j ∈ y then 1 else 0) +
    (if j ∈ z then 1 else 0) = (1 : ℕ)

private theorem Hits.swap₁₂ {x y z} (h : Hits x y z) : Hits y x z := by
  intro j
  rw [add_comm (if j ∈ y then 1 else 0)]
  exact h j

private theorem Hits.swap₂₃ {x y z} (h : Hits x y z) : Hits x z y := by
  intro j
  rw [add_right_comm]
  exact h j

private theorem cyclicPred {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (i - 1).val + 1 = i.val ∨ ((i - 1).val + 1 = n ∧ i.val = 0) := by
  have one : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  have h := Fin.val_add (i - 1) 1
  rw [sub_add_cancel, one] at h
  by_cases he : (i - 1).val + 1 = n
  · rw [he, Nat.mod_self] at h
    exact .inr ⟨he, h⟩
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    exact .inl h.symm

/-- On even rims, double each of the two alternating matchings and the spoke matching. -/
theorem evenCover {n : ℕ} [NeZero n] (hn : 3 ≤ n) (he : n % 2 = 0)
    (e : Equiv.Perm (Fin n)) : Cover e := by
  let rim := fun (_ : Bool) (x : Fin n) =>
    if x.val % 2 = 0 then ({0, 1} : Finset (Fin 6)) else {2, 3}
  refine ⟨rim, fun _ => {4, 5}, ?_, ?_, ?_⟩
  · intro r i
    unfold rim
    split <;> decide
  · intro i
    change ({4, 5} : Finset (Fin 6)).card = 2
    decide
  · intro r i
    let x := if r then e i else i
    change Hits (rim r (x - 1)) (rim r x) {4, 5}
    have hp := cyclicPred hn x
    have h : Hits {0, 1} {2, 3} {4, 5} := by unfold Hits; decide
    unfold rim
    split_ifs <;> first | exact h | exact h.swap₁₂ | omega

namespace Arcs

-- The two summands keep the single-spoke matchings separate from the tour colours.
private noncomputable def slots : Fin 2 ⊕ Colour ≃ Fin 6 :=
  (Equiv.sumCongr (Equiv.refl (Fin 2))
    (Fintype.equivFinOfCardEq (α := Colour) (n := 4) (by simp [Colour, Bit]))).trans
    finSumFinEquiv

private noncomputable def pack (s : Finset (Fin 2)) (t : Duo) : Finset (Fin 6) :=
  (s.disjSum t).map slots.toEmbedding

@[simp] private theorem pack_card (s t) : (pack s t).card = s.card + t.card := by
  simp [pack]

@[simp] private theorem pack_base (k : Fin 2) (s t) : slots (.inl k) ∈ pack s t ↔ k ∈ s := by
  rw [pack, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.inl_mem_disjSum]

@[simp] private theorem pack_colour (c : Colour) (s t) : slots (.inr c) ∈ pack s t ↔ c ∈ t := by
  rw [pack, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.inr_mem_disjSum]

-- The two possible local partitions, up to reordering the three incident edges.
private theorem tourHits {x y : Colour} (h : x ≠ y) :
    Hits (pack {1} {x}) (pack {0} {y}) (pack ∅ ({x, y} : Duo)ᶜ) := by
  intro j
  obtain ⟨k | c, rfl⟩ := slots.surjective j
  · fin_cases k <;> simp
  · by_cases hx : c = x
    · subst c; simp [h]
    · by_cases hy : c = y <;> simp [hx, hy, Ne.symm h]

private theorem insideHits (s : Duo) : Hits (pack ∅ sᶜ) (pack .univ ∅) (pack ∅ s) := by
  intro j
  obtain ⟨k | c, rfl⟩ := slots.surjective j
  · simp
  · by_cases hc : c ∈ s <;> simp [hc]

variable {n : ℕ} {a : Arcs n}

private theorem arcOdd (a : Arcs n) (r : Bool) : a.len r % 2 = 1 := by
  cases r
  · exact a.oddC
  · exact a.oddD

private theorem arcLT (a : Arcs n) (r : Bool) : a.len r < n := by
  cases r
  · exact a.d.isLt
  · exact (a.f a.d).isLt

-- Name the witnesses of Filled so the two rows can use the same local formulas.
private structure Paint (a : Arcs n) where
  inc : a.Visit → Colour
  out : a.Visit → Colour
  row : Slot n → Duo
  sp : Slot n → Duo
  distinct : ∀ v, inc v ≠ out v
  adj : ∀ v w : a.Visit, a.key v < a.key w →
    (∀ z : a.Visit, a.key v < a.key z → a.key z < a.key w → False) → out v = inc w
  wrap : ∀ v w : a.Visit, (∀ z : a.Visit, a.key z ≤ a.key v) →
    (∀ z : a.Visit, a.key w ≤ a.key z) → out v = inc w
  atTour : ∀ v : a.Visit,
    (if a.corner v then row v else sp v) = ({inc v, out v} : Duo)ᶜ
  inside : ∀ v, ¬ a.onTour v → row v = (sp v)ᶜ
  rowEdge : ∀ v : Slot n, v.2.val ≤ a.len v.1 → row v = row (step v) ∧ (row v).card = 2
  spokeEdge : ∀ v, a.corner v = false → sp v = sp (a.spoke v) ∧ (sp v).card = 2

-- On the first row the positive indices run backwards; on the second they run forwards.
private theorem keyRange (z : a.Visit) :
    a.key z = 0 ∨ (0 < a.key z ∧ a.key z < n - a.len false) ∨ a.key z = n ∨
    (2*n ≤ a.key z ∧ a.key z < 3*n - a.len true) ∨ a.key z = 3*n := by
  rcases z with ⟨⟨r, i⟩, hi⟩
  cases r <;> simp only [onTour, key, Bool.false_eq_true, ite_false, ite_true] at hi ⊢ <;>
    split_ifs <;> omega

namespace Paint
variable (p : Paint a)

-- Across gaps in the numerical keys, use the last and first possible keys on each side.
private theorem consecutive (v w : a.Visit)
    (h : a.key v + 1 = a.key w ∨
      (a.key v = n - a.len false - 1 ∧ a.key w = n) ∨
      (a.key v = n ∧ a.key w = 2*n) ∨
      (a.key v = 3*n - a.len true - 1 ∧ a.key w = 3*n)) : p.out v = p.inc w := by
  have := a.arcLT true
  apply p.adj
  · omega
  · intro z
    have := keyRange z
    omega

-- `prev` and `next` face decreasing and increasing row positions, respectively.
private def prev (v : a.Visit) := if v.val.1 then p.inc v else p.out v
private def next (v : a.Visit) := if v.val.1 then p.out v else p.inc v

private theorem diff (v : a.Visit) : p.prev v ≠ p.next v := by
  unfold prev next
  split
  · exact p.distinct v
  · exact (p.distinct v).symm

private theorem tourPair (v : a.Visit) :
    (if a.corner v then p.row v else p.sp v) = ({p.prev v, p.next v} : Duo)ᶜ := by
  rw [p.atTour]
  unfold prev next
  split
  · rfl
  · rw [Finset.pair_comm]

private theorem advance {r : Bool} (y i : Fin n) (hy : a.len r ≤ y.val)
    (hi : a.onTour (r, i)) (h : y.val + 1 = i.val ∨ (y.val + 1 = n ∧ i.val = 0)) :
    p.next ⟨(r, y), .inr hy⟩ = p.prev ⟨(r, i), hi⟩ := by
  have ho := a.arcOdd r
  cases r <;> simp only [prev, next, Bool.false_eq_true, ite_false, ite_true]
  · symm
    apply p.consecutive
    simp only [key, Bool.false_eq_true, ite_false]
    split_ifs <;> omega
  · apply p.consecutive
    simp only [key, ite_true]
    split_ifs <;> omega

/-- On the odd arc the even starts carry row pairs and the odd starts carry both
single-spoke matchings. On the other arc the latter alternate alongside a tour colour. -/
private noncomputable def rim (r : Bool) (i : Fin n) : Finset (Fin 6) :=
  if h : a.len r ≤ i.val then
    pack (if i.val % 2 = 1 then {0} else {1}) {p.next ⟨(r, i), .inr h⟩}
  else if i.val % 2 = 0 then pack ∅ (p.row (r, i)) else pack .univ ∅

private noncomputable def localSp (r : Bool) (i : Fin n) : Finset (Fin 6) :=
  if h : i.val = 0 then pack {0} {p.next ⟨(r, i), .inl h⟩}
  else if h : i.val = a.len r then pack {1} {p.prev ⟨(r, i), .inr h.ge⟩}
  else pack ∅ (p.sp (r, i))

private theorem rimCard (r : Bool) (i : Fin n) : (p.rim r i).card = 2 := by
  unfold rim
  split
  · split <;> simp
  · have hc := (p.rowEdge (r, i) (by change i.val ≤ a.len r; omega)).2
    split <;> simp [hc]

private theorem spokeCard (r : Bool) (i : Fin n) : (p.localSp r i).card = 2 := by
  unfold localSp
  split
  · simp
  · split
    · simp
    · rename_i hz hd
      have hc : a.corner (r, i) = false := by simp [corner, hz, hd]
      simp [(p.spokeEdge _ hc).2]

-- The two tour transitions between rows are exactly the two corner spokes.
private theorem spokesAgree [NeZero n] (i : Fin n) :
    p.localSp false i = p.localSp true (a.f i) := by
  have zero : (a.f i).val = 0 ↔ i.val = 0 := by
    refine ⟨fun h => ?_, a.zero i⟩
    have he : a.f i = a.f 0 := Fin.ext (h.trans (a.zero 0 rfl).symm)
    rw [a.f.injective he]; rfl
  have endpoint : (a.f i).val = a.len true ↔ i.val = a.len false := by
    change (a.f i).val = (a.f a.d).val ↔ i.val = a.d.val
    simp only [Fin.val_inj, a.f.injective.eq_iff]
  by_cases hz : i.val = 0
  · have hzf := zero.mpr hz
    rw [localSp, localSp, dite_eq_left hz, dite_eq_left hzf]
    apply congrArg (fun c => pack {0} {c})
    simp only [next, Bool.false_eq_true, ite_false, ite_true]
    symm
    apply p.wrap
    · intro z
      have := keyRange z
      rw [show a.key (true, a.f i) = 3*n by simp [key, hzf]]
      omega
    · intro z
      simp [key, hz]
  · rw [localSp, localSp, dite_eq_right hz, dite_eq_right (mt zero.mp hz)]
    by_cases hd : i.val = a.len false
    · have hdf := endpoint.mpr hd
      rw [dite_eq_left hd, dite_eq_left hdf]
      apply congrArg (fun c => pack {1} {c})
      simp only [prev, Bool.false_eq_true, ite_false, ite_true]
      apply p.consecutive
      have ho := a.arcOdd true
      simp only [key, Bool.false_eq_true, ite_false, ite_true]
      split_ifs <;> omega
    · rw [dite_eq_right hd, dite_eq_right (mt endpoint.mp hd)]
      have hc : a.corner (false, i) = false := by simp [corner, hz, hd]
      exact congrArg (pack ∅) (p.spokeEdge _ hc).1

private theorem singleSpokes [NeZero n] (i : Fin n) :
    (0 ∈ p.localSp false i ↔ i = 0) ∧ (1 ∈ p.localSp false i ↔ i = a.d) := by
  change (slots (.inl 0) ∈ p.localSp false i ↔ i = 0) ∧
    (slots (.inl 1) ∈ p.localSp false i ↔ i = a.d)
  have hzero : i = 0 ↔ i.val = 0 := Fin.ext_iff
  have hend : i = a.d ↔ i.val = a.len false := Fin.ext_iff
  have ho := a.arcOdd false
  rw [hzero, hend]
  unfold localSp
  by_cases hz : i.val = 0
  · have hd : i.val ≠ a.len false := by omega
    rw [dite_eq_left hz, pack_base, pack_base]
    exact ⟨iff_of_true (by simp) hz, iff_of_false (by simp) hd⟩
  rw [dite_eq_right hz]
  by_cases hd : i.val = a.len false
  · rw [dite_eq_left hd, pack_base, pack_base]
    exact ⟨iff_of_false (by simp) hz, iff_of_true (by simp) hd⟩
  · rw [dite_eq_right hd, pack_base, pack_base]
    exact ⟨iff_of_false (by simp) hz, iff_of_false (by simp) hd⟩

-- For an edge ending on the odd arc, identify its row pair at the far endpoint.
private theorem before {r : Bool} (y i : Fin n) (h : y.val + 1 = i.val)
    (hi : i.val ≤ a.len r) :
    p.rim r y = if i.val % 2 = 1 then pack ∅ (p.row (r, i)) else pack .univ ∅ := by
  have hy : y.val < a.len r := by omega
  rw [rim, dite_eq_right (not_le.mpr hy)]
  by_cases he : y.val % 2 = 0
  · rw [ite_eq_left he, ite_eq_left (by omega : i.val % 2 = 1)]
    have hs : step (r, y) = (r, i) := by simp [step, he, h]
    have hr := (p.rowEdge (r, y) hy.le).1
    rw [hs] at hr
    rw [hr]
  · rw [ite_eq_right he, ite_eq_right (by omega : ¬ i.val % 2 = 1)]

private theorem vertex (r : Bool) (y i : Fin n)
    (h : y.val + 1 = i.val ∨ (y.val + 1 = n ∧ i.val = 0)) :
    Hits (p.rim r y) (p.rim r i) (p.localSp r i) := by
  have ho := a.arcOdd r
  have hl := a.arcLT r
  have hn := a.oddN
  by_cases hz : i.val = 0
  · let v : a.Visit := ⟨(r, i), .inl hz⟩
    have hc : a.corner (r, i) = true := by simp [corner, hz]
    have hp : p.row (r, i) = ({p.prev v, p.next v} : Duo)ᶜ := by
      simpa only [ite_eq_left hc] using p.tourPair ⟨(r, i), .inl hz⟩
    have hy : a.len r ≤ y.val := by omega
    rw [rim, dite_eq_left hy, ite_eq_right (by omega : ¬ y.val % 2 = 1),
      p.advance y i hy v.property h, rim, dite_eq_right (by omega : ¬ a.len r ≤ i.val),
      ite_eq_left (by omega : i.val % 2 = 0), localSp, dite_eq_left hz, hp]
    exact (tourHits (p.diff v)).swap₂₃
  rw [localSp, dite_eq_right hz]
  by_cases hd : i.val = a.len r
  · let v : a.Visit := ⟨(r, i), .inr hd.ge⟩
    have hc : a.corner (r, i) = true := by simp [corner, hd]
    have hp : p.row (r, i) = ({p.prev v, p.next v} : Duo)ᶜ := by
      simpa only [ite_eq_left hc] using p.tourPair ⟨(r, i), .inr hd.ge⟩
    have hi : i.val % 2 = 1 := by omega
    rw [dite_eq_left hd, p.before y i (by omega) hd.le, ite_eq_left hi, hp,
      rim, dite_eq_left hd.ge, ite_eq_left hi]
    exact (tourHits (p.diff v)).swap₁₂.swap₂₃.swap₁₂
  rw [dite_eq_right hd]
  by_cases hi : i.val < a.len r
  · have hoff : ¬ a.onTour (r, i) := by simp [onTour, hz, hi]
    rw [p.before y i (by omega) hi.le, rim, dite_eq_right (not_le.mpr hi), p.inside _ hoff]
    by_cases he : i.val % 2 = 0
    · rw [ite_eq_right (by omega : ¬ i.val % 2 = 1), ite_eq_left he]
      exact (insideHits _).swap₁₂
    · rw [ite_eq_left (by omega : i.val % 2 = 1), ite_eq_right he]
      exact insideHits _
  · have hy : a.len r ≤ y.val := by omega
    let v : a.Visit := ⟨(r, i), .inr (not_lt.mp hi)⟩
    have hc : a.corner (r, i) = false := by simp [corner, hz, hd]
    have hp : p.sp (r, i) = ({p.prev v, p.next v} : Duo)ᶜ := by
      simpa only [hc, Bool.false_eq_true, ite_false] using
        p.tourPair ⟨(r, i), .inr (not_lt.mp hi)⟩
    rw [rim, dite_eq_left hy, p.advance y i hy v.property h, rim, dite_eq_left (not_lt.mp hi), hp]
    by_cases he : i.val % 2 = 1
    · rw [ite_eq_right (by omega : ¬ y.val % 2 = 1), ite_eq_left he]
      exact tourHits (p.diff v)
    · rw [ite_eq_left (by omega : y.val % 2 = 1), ite_eq_right he, Finset.pair_comm]
      exact (tourHits (p.diff v).symm).swap₁₂

end Paint

/-- Slots 0 and 1 use just the spokes at 0 and `d`, respectively. -/
theorem singleSpokeCover {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Arcs n) (h : a.Filled) :
    ∃ (rim : Bool → Fin n → Finset (Fin 6)) (sp : Fin n → Finset (Fin 6)),
      (∀ i, (0 ∈ sp i ↔ i = 0) ∧ (1 ∈ sp i ↔ i = a.d)) ∧
      (∀ r i, (rim r i).card = 2) ∧ (∀ i, (sp i).card = 2) ∧
      ∀ (r : Bool) (i : Fin n) (j : Fin 6),
        let x := if r then a.f i else i
        (if j ∈ rim r (x-1) then 1 else 0) + (if j ∈ rim r x then 1 else 0) +
          (if j ∈ sp i then 1 else 0) = (1 : ℕ) := by
  obtain ⟨inc, out, row, sp, hd, ha, hw, ht, hi, hr, hs⟩ := h
  let p : Paint a := ⟨inc, out, row, sp, hd, ha, hw, ht, hi, hr, hs⟩
  refine ⟨p.rim, p.localSp false, p.singleSpokes, p.rimCard, p.spokeCard false, ?_⟩
  intro r i
  cases r
  · exact p.vertex false (i-1) i (cyclicPred hn i)
  · rw [p.spokesAgree i]
    exact p.vertex true (a.f i-1) (a.f i) (cyclicPred hn (a.f i))

theorem cover {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Arcs n) (h : a.Filled) : Cover a.f := by
  obtain ⟨rim, sp, _, hr, hs, hv⟩ := a.singleSpokeCover hn h
  exact ⟨rim, sp, hr, hs, hv⟩

end Arcs
end BF
