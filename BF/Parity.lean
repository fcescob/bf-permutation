import BF.ParityTransfer

/-! Four-colour extension from a nonsingular cross-block. We sum simultaneously
across the two non-visit smoothings at each ordinary chord. -/
namespace BF
namespace Parity

variable {I : Type} (T : (I → Bit) →ₗ[Bit] (I → Bit))

private def coord (i : I) : (I → Bit) →ₗ[Bit] Bit := LinearMap.proj i

private def readings (A : Finset I) : (I → Bit) →ₗ[Bit] (A → Colour) :=
  LinearMap.pi fun i : A => (coord i.val).prod ((coord i.val).comp T)

/-- The visit pairing imposes zero increment. -/
private def visits (O A : Finset I) : (I → Bit) →ₗ[Bit] Frame O A :=
  (LinearMap.pi fun i : O => coord i.val).prod (readings T A)

/-- The other two pairings require `T x i = 0` or `T x i = x i`. -/
private def smooth (O A : Finset I) (s : O → Bit) : (I → Bit) →ₗ[Bit] Frame O A :=
  (LinearMap.pi fun i : O => (coord i.val).comp T + s i • coord i.val).prod (readings T A)

private def bracket (x y : I → Bit) (i : I) := det (x i, T x i) (y i, T y i)

private theorem ordinary_zero {O A : Finset I} {s : O → Bit} {x y : I → Bit}
    (hx : (smooth T O A s x).1 = 0) (hy : (smooth T O A s y).1 = 0) (i : O) :
    bracket T x y i = 0 := by
  have px : T x i + s i * x i = 0 := congrFun hx i
  have py : T y i + s i * y i = 0 := congrFun hy i
  change x i * T y i + T x i * y i = 0
  rw [CharTwo.add_eq_zero.mp px, CharTwo.add_eq_zero.mp py, CharTwo.add_eq_zero]
  ring

private def score (O A : Finset I) (b : I) (s : O → Bit) (x y : I → Bit) : Bit :=
  allowed (smooth T O A s x) (smooth T O A s y) * bracket T x y b

private theorem allowed_readings {U V : Type} [Fintype U] [Fintype V]
    {p q : Frame U V} (h : allowed p q ≠ 0) :
    p.1 = 0 ∧ q.1 = 0 ∧ ∀ i, det (p.2 i) (q.2 i) = 1 := by
  unfold allowed at h
  split_ifs at h with hq hp
  · subst q
    exact ⟨hp, rfl, fun i => rot_det (p.2 i) (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _))⟩
  · exact (h rfl).elim
  · exact (h rfl).elim

private theorem bit_one : ∀ t : Bit, t ≠ 0 → t = 1 := by decide

/-- Testing one B-chord suffices when there are at most two of them. -/
private theorem last_mark {J : Type} [Fintype J] [DecidableEq J] (d : J → Bit) (b : J)
    (hc : Fintype.card J ≤ 2) (hb : d b ≠ 0) (hs : ∑ i, d i = ∑ _ : J, (1 : Bit)) :
    ∀ i, d i = 1 := by
  intro i
  have h := bit_one _ hb
  by_cases hi : b = i
  · exact hi ▸ h
  have hu : ({b, i} : Finset J) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [hi] using hc)
  rw [← hu, Finset.sum_pair hi, Finset.sum_pair hi, h] at hs
  exact add_left_cancel hs

variable [DecidableEq I]

private theorem unit_ne_zero (i : I) : (Pi.single i 1 : I → Bit) ≠ 0 := by
  intro h
  have e := congrFun h i
  simp at e

/-- When the increment is zero, switching this pairing leaves the equation unchanged. -/
private theorem flip {O A : Finset I} (s : O → Bit) (x : I → Bit) (i : O) (h : x i = 0) :
    smooth T O A (s + Pi.single i 1) x = smooth T O A s x := by
  refine Prod.ext ?_ rfl
  funext j
  change T x j + (s + Pi.single i 1 : O → Bit) j * x j = T x j + s j * x j
  by_cases he : j = i
  · subst j; simp [h]
  · simp [Pi.single_eq_of_ne he]

/-- Binary smoothing expansion at a fixed assignment. If some ordinary increment
vanishes, the smoothings cancel in pairs. Otherwise there is just one smoothing. -/
private theorem binary_column (O A : Finset I) (x : I → Bit) :
    ∑ s : O → Bit, (if smooth T O A s x = 0 then (1 : Bit) else 0) =
      if visits T O A x = (1, 0) then 1 else 0 := by
  by_cases hu : ∀ i : O, x i = 1
  · have u : (visits T O A x).1 = 1 := funext hu
    have he (s : O → Bit) : (smooth T O A s x).1 = 0 ↔ s = fun i : O => T x i := by
      simp only [funext_iff]
      apply forall_congr'
      intro i
      change T x i + s i * x i = 0 ↔ s i = T x i
      rw [hu i, mul_one, CharTwo.add_eq_zero, eq_comm]
    have eq (s : O → Bit) : smooth T O A s x = 0 ↔
        s = (fun i : O => T x i) ∧ (visits T O A x).2 = 0 :=
      Prod.ext_iff.trans (and_congr (he s) Iff.rfl)
    simp only [eq, ite_and, Fintype.sum_ite_eq']
    simp [Prod.ext_iff, u]
  · push Not at hu
    obtain ⟨i, hi⟩ := hu
    have hv : visits T O A x ≠ (1, 0) := fun h => hi (congrFun (congrArg Prod.fst h) i)
    rw [ite_eq_right hv]
    apply shift_zero _ (unit_ne_zero i)
    intro s
    rw [flip T s x i (by_contra fun h => hi (bit_one _ h))]

variable [Fintype I] {A B : Finset I}

private abbrev ordinary (A B : Finset I) := (A ∪ B)ᶜ

/-- The frame has exactly the size of the original binary space. Thus once its
kernel is trivial it gives arbitrary prescribed A-readings and ordinary rows. -/
private theorem frame_card (hd : Disjoint A B) (hc : A.card = B.card) :
    Fintype.card (I → Bit) = Fintype.card (Frame (ordinary A B) A) := by
  have n : Fintype.card I = (ordinary A B).card + (A.card + A.card) := by
    have h := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hd] at h
    rw [ordinary, Finset.card_compl, Finset.card_union_of_disjoint hd]
    omega
  simp only [Frame, Colour, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    n, pow_add, mul_pow]

private theorem binary_sum (hd : Disjoint A B) (hc : A.card = B.card)
    (hu : ∀ x, (∀ i, i ∉ B → x i = 0) → (∀ i ∈ A, T x i = 0) → x = 0) :
    ∑ s : ordinary A B → Bit, ∑ x, (if smooth T (ordinary A B) A s x = 0 then (1 : Bit) else 0)
      = 1 := by
  have hinj : Function.Injective (visits T (ordinary A B) A) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have ho (i : ordinary A B) : x i = 0 := congrFun (congrArg Prod.fst hx) i
    have ha (i : A) : (x i, T x i) = (0, 0) := congrFun (congrArg Prod.snd hx) i
    apply hu x
    · intro i hi
      by_cases h : i ∈ A
      · exact congrArg Prod.fst (ha ⟨i, h⟩)
      · exact ho ⟨i, by simp [ordinary, h, hi]⟩
    · intro i hi
      exact congrArg Prod.snd (ha ⟨i, hi⟩)
  let e := Equiv.ofBijective (visits T (ordinary A B) A)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, frame_card hd hc⟩)
  rw [Finset.sum_comm]
  simp_rw [binary_column]
  exact (e.sum_comp (fun p => if p = (1, 0) then (1 : Bit) else 0)).trans
    (Fintype.sum_ite_eq' _ (fun _ => 1))

/-- The global alternating identity restricts to equality of the two marked forms. -/
private theorem conserved (hd : Disjoint A B)
    (ht : ∀ x y, ∑ i, (x i * T y i + y i * T x i) = 0)
    (s : ordinary A B → Bit) (x y : I → Bit)
    (hx : (smooth T (ordinary A B) A s x).1 = 0)
    (hy : (smooth T (ordinary A B) A s y).1 = 0) :
    form (readings T B x) (readings T B y) =
      form (smooth T (ordinary A B) A s x).2 (smooth T (ordinary A B) A s y).2 := by
  have h : ∑ i, bracket T x y i = 0 := by
    simpa only [bracket, det, mul_comm] using ht x y
  have ho : ∑ i ∈ (A ∪ B)ᶜ, bracket T x y i = 0 :=
    Finset.sum_eq_zero fun i hi => ordinary_zero T hx hy ⟨i, hi⟩
  rw [← Finset.sum_add_sum_compl (A ∪ B), ho, add_zero, Finset.sum_union hd,
    CharTwo.add_eq_zero, ← Finset.sum_attach A, ← Finset.sum_attach B] at h
  exact h.symm

/-- Colour smoothing expansion at fixed `x,y`. A nonzero sum forces the
increment pair at each ordinary index to be nonzero, and gives a valid smoothing. -/
private theorem extract (hd : Disjoint A B) (hc : A.card = B.card) (hk : A.card ≤ 2)
    (ht : ∀ x y, ∑ i, (x i * T y i + y i * T x i) = 0)
    (b : B) (x y : I → Bit)
    (h : ∑ s, score T (ordinary A B) A b s x y ≠ 0) :
    ∀ i, (x i, y i) ≠ (0, 0) ∧
      det (x i, y i) (T x i, T y i) = if i ∈ A ∪ B then 1 else 0 := by
  have nonzero (i : ordinary A B) : (x i, y i) ≠ (0, 0) := by
    intro hi
    apply h
    apply shift_zero _ (unit_ne_zero i)
    intro s
    unfold score
    rw [flip T s x i (congrArg Prod.fst hi), flip T s y i (congrArg Prod.snd hi)]
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  unfold score at hs
  obtain ⟨hx, hy, ha⟩ := allowed_readings (left_ne_zero_of_mul hs)
  have hb : ∀ i : B, bracket T x y i = 1 := by
    refine last_mark (fun i : B => bracket T x y i) b (by simpa [← hc] using hk)
      (right_ne_zero_of_mul hs) ?_
    change form (readings T B x) (readings T B y) = _
    rw [conserved T hd ht s x y hx hy, form, Finset.sum_eq_card_nsmul (fun i _ => ha i),
      Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_coe, Fintype.card_coe, hc]
  intro i
  rw [show det (x i, y i) (T x i, T y i) = bracket T x y i by simp [bracket, det, mul_comm]]
  split
  · rename_i hi
    have he : bracket T x y i = 1 := by
      rcases Finset.mem_union.mp hi with hA | hB
      · exact ha ⟨i, hA⟩
      · exact hb ⟨i, hB⟩
    refine ⟨?_, he⟩
    intro hxy
    obtain ⟨hxi, hyi⟩ := Prod.mk.inj hxy
    simp [bracket, det, hxi, hyi] at he
  · rename_i hi
    let j : ordinary A B := ⟨i, Finset.mem_compl.mpr hi⟩
    exact ⟨nonzero j, ordinary_zero T hx hy j⟩

end Parity

open Parity in
theorem extension : Extension := by
  intro I _ _ T A B hd hc hk ht hu
  by_cases h : B.Nonempty
  · obtain ⟨b, hb⟩ := h
    let j : B := ⟨b, hb⟩
    have hcount : ∑ s, ∑ x, ∑ y, score T (ordinary A B) A b s x y ≠ 0 := by
      apply ne_of_eq_of_ne _ one_ne_zero
      refine Eq.trans ?_ (binary_sum T hd hc hu)
      refine Finset.sum_congr rfl fun s _ => ?_
      exact smoothed (smooth T (ordinary A B) A s) (readings T B) j
        (by simpa using hc) (frame_card hd hc) (conserved T hd ht s)
    rw [Finset.sum_comm] at hcount
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcount
    rw [Finset.sum_comm] at hx
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ⟨x, y, extract T hd hc hk ht j x y hy⟩
  · have hb := Finset.not_nonempty_iff_eq_empty.mp h
    have ha := Finset.card_eq_zero.mp (hc.trans (Finset.card_eq_zero.mpr hb))
    exact ⟨1, 0, by simp [ha, hb, det]⟩

end BF
