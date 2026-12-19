import BF.Window

/-! Read the window constraints from actual cyclic distances. The tracing argument
uses only the square of the profile indexed by the chosen C arc. -/
namespace BF
namespace Geometry

variable {n : ℕ}

private theorem valSub (x y : Fin n) :
    (x-y).val = if x.val < y.val then n-y.val+x.val else x.val-y.val := by
  rw [Fin.val_sub]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show n-y.val+x.val = x.val-y.val+n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private def gap (x y : Fin n) := (y-x).val

private theorem gap_pos {x y : Fin n} (h : x ≠ y) : 0 < gap x y := by
  rw [ne_eq, Fin.ext_iff] at h
  unfold gap
  rw [valSub]
  split <;> omega

private theorem encode_one (t : ℕ) : encode n t = 1 ↔ t = 1 := by
  unfold encode
  split
  · rename_i h; simp [h]
  split_ifs <;> omega

private theorem parity (ho : n % 2 = 1) (t : ℕ) :
    forward (encode n t) = (t % 2 == 1) := by
  unfold forward encode
  split_ifs <;> congr 1 <;> omega

private theorem tags (hn : 3 ≤ n) (ho : n % 2 = 1) {x y : Fin n} (h : x ≠ y) :
    encode n (gap x y) ∈ [1,2,3,4] ∧ encode n (gap y x) = revTag (encode n (gap x y)) := by
  have ha := gap_pos h
  have hb := gap_pos h.symm
  have hab : gap x y + gap y x = n := by
    rw [ne_eq, Fin.ext_iff] at h
    unfold gap
    rw [valSub, valSub]
    split_ifs <;> omega
  generalize gap x y = a, gap y x = b at *
  by_cases h₁ : a = 1
  · simp [encode, h₁, show b ≠ 0 by omega, show b ≠ 1 by omega, show b+1 = n by omega, revTag]
  by_cases h₂ : b = 1
  · simp [encode, h₂, show a ≠ 0 by omega, h₁, show a+1 = n by omega, revTag]
  have hp : a % 2 = 0 ∧ b % 2 = 1 ∨ a % 2 = 1 ∧ b % 2 = 0 := by omega
  rcases hp with ⟨pa,pb⟩ | ⟨pa,pb⟩ <;>
    simp [encode, show a ≠ 0 by omega, show b ≠ 0 by omega, h₁, h₂,
      show a+1 ≠ n by omega, show b+1 ≠ n by omega, pa, pb, revTag]

variable [NeZero n]

/-- The two gaps sum to the direct gap, plus one odd circumference exactly
when the second leg wraps past the origin. -/
private theorem noWrap (ho : n % 2 = 1) (x y z : Fin n) :
    ((forward (encode n (gap x y)) != forward (encode n (gap y z))) ==
      forward (encode n (gap x z))) = true ↔ gap x y ≤ gap x z := by
  have hs : gap y z = if gap x z < gap x y then n - gap x y + gap x z
      else gap x z - gap x y := by
    unfold gap
    rw [← sub_sub_sub_cancel_right z y x, valSub (z-x) (y-x)]
  rw [parity ho, parity ho, parity ho,
    beq_iff_eq, Bool.eq_iff_iff, bne_iff_ne, ne_eq, Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  have hxy : gap x y < n := (y-x).isLt
  split at hs <;> omega

private theorem ofNatAdd (a x : ℕ) :
    Fin.ofNat n (a+x) = Fin.ofNat n a + Fin.ofNat n x := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_ofNat]
  exact Nat.add_mod _ _ _

private def point (e : Equiv.Perm (Fin n)) (i : Fin n) (x : ℕ) := e (i + Fin.ofNat n x)

private theorem point_eq (e : Equiv.Perm (Fin n)) (i : Fin n) {x y : ℕ}
    (hx : x < n) (hy : y < n) : point e i x = point e i y ↔ x = y := by
  simp only [point, Equiv.apply_eq_iff_eq, add_right_inj, Fin.ext_iff, Fin.val_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

variable {e : Equiv.Perm (Fin n)} {i : Fin n} {k : ℕ} {g : Profile}

private theorem around_iff (ho : n % 2 = 1) (hk : k ≤ n) (hg : Agree k g (profile e i))
    {x y z : ℕ} (hx : x < k) (hy : y < k) (hz : z < k) :
    around g x y z = true ↔ gap (point e i x) (point e i y) < gap (point e i x) (point e i z) := by
  have he : gap (point e i x) (point e i y) = gap (point e i x) (point e i z) ↔ y = z := by
    rw [gap, gap, Fin.val_inj, sub_left_inj, point_eq _ _ (hy.trans_le hk) (hz.trans_le hk)]
  rw [around, hg x y hx hy, hg y z hy hz, hg x z hx hz,
    Bool.and_eq_true, bne_iff_ne]
  erw [noWrap ho (point e i x) (point e i y) (point e i z)]
  omega

private theorem shape (hn : 3 ≤ n) (ho : n % 2 = 1) (hk : k ≤ n)
    (hg : Agree k g (profile e i)) : Shape k g where
  diag x hx := by rw [hg x x hx hx]; simp [profile, encode]
  tags x y hxy hy := by
    have hx := hxy.trans hy
    rw [hg x y hx hy, hg y x hy hx]
    exact tags hn ho ((point_eq e i (hx.trans_le hk) (hy.trans_le hk)).not.mpr hxy.ne)
  trans x y z hx hy hz := by
    have h0 : 0 < k := by omega
    rw [around_iff ho hk hg h0 hx hy, around_iff ho hk hg h0 hy hz, around_iff ho hk hg h0 hx hz]
    exact lt_trans
  unit x y z hx hy hz hxz hu := by
    rw [hg x y hx hy] at hu
    have h1 : gap (point e i x) (point e i y) = 1 := (encode_one _).mp hu
    have hp := gap_pos ((point_eq e i (hx.trans_le hk) (hz.trans_le hk)).not.mpr hxz)
    rw [Bool.eq_false_iff, ne_eq, around_iff ho hk hg hx hz hy]
    omega

private theorem valOne (hn : 3 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private theorem step_one (hn : 3 ≤ n) (x y : Fin n) : x + 1 = y ↔ gap x y = 1 := by
  rw [add_comm, eq_comm, ← sub_eq_iff_eq_add, ← Fin.val_inj, valOne hn, gap]

private theorem step_unit (hn : 3 ≤ n) (x y : Fin n) (s : Bool) :
    hop s x = y ↔ unitAt (encode n (gap x y)) s = true := by
  cases s
  · have hm : (-(1 : Fin n)).val = n-1 := by
      rw [← zero_sub, valSub, Fin.val_zero, valOne hn]
      simp
    change x-1 = y ↔ (encode n (gap x y) == 4) = true
    rw [← neg_add_eq_sub, eq_comm, ← sub_eq_iff_eq_add, ← Fin.val_inj, hm, beq_iff_eq, gap]
    unfold encode
    split
    · rename_i h; simp [h]; omega
    split_ifs <;> omega
  · change x+1 = y ↔ (encode n (gap x y) == 1) = true
    rw [step_one hn, beq_iff_eq, encode_one]

private theorem rank_eq (e : Equiv.Perm (Fin n)) (i : Fin n) (p : Port) {y : ℕ} (hy : y < n) :
    rank e i p = y ↔ hop p.2 (point e i p.1) = point e i y := by
  have hv : (Fin.ofNat n y).val = y := by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hy]
  unfold rank
  conv_lhs => rhs; rw [← hv]
  rw [Fin.val_inj, sub_eq_iff_eq_add, add_comm (Fin.ofNat n y), Equiv.symm_apply_eq]
  rfl

/-- For opposite ports naming the same outside vertex the gap is two.
The only strictly intermediate point would itself have that outside rank. -/
private theorem tied_gap (hn : 5 ≤ n) (ho : n % 2 = 1) (hk : k ≤ n)
    (hg : Agree k g (profile e i)) {x y : ℕ} (hx : x < k) (hy : y < k)
    (he : point e i x + 1 = point e i y - 1) (hout : k ≤ rank e i (x,true)) :
    (g x y == 2 && (List.range k).all fun z => z == x || z == y || !around g x z y) = true := by
  have hd : gap (point e i x) (point e i y) = 2 := by
    have h : point e i y - point e i x = 1+1 := by
      rw [sub_eq_iff_eq_add, eq_add_of_sub_eq he.symm]
      abel
    rw [gap, h, Fin.val_add, valOne (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rw [hg x y hx hy]
    change encode n (gap (point e i x) (point e i y)) = 2
    rw [hd, encode]
    simp [show 2 + 1 ≠ n by omega]
  intro z hz
  replace hz := List.mem_range.mp hz
  by_cases hzx : z = x
  · simp [hzx]
  have hp := gap_pos ((point_eq e i (hx.trans_le hk) (hz.trans_le hk)).not.mpr (Ne.symm hzx))
  have h1 : gap (point e i x) (point e i z) ≠ 1 := by
    intro hu
    have : rank e i (x,true) = z := (rank_eq e i _ (hz.trans_le hk)).mpr
      ((step_one (by omega) _ _).mpr hu)
    omega
  have ha : around g x z y = false := by
    rw [Bool.eq_false_iff, ne_eq, around_iff ho hk hg hx hz hy]
    omega
  simp [ha]

private theorem tie (hn : 5 ≤ n) (ho : n % 2 = 1) (hk : k ≤ n)
    (hg : Agree k g (profile e i)) (p r : Port) (hp : p.1 < k) (hr : r.1 < k)
    (hout : k ≤ rank e i p) (ht : rank e i p = rank e i r) : tieOK k g p r = true := by
  have he : hop p.2 (point e i p.1) = hop r.2 (point e i r.1) := by
    unfold rank at ht
    rw [Fin.val_inj, sub_left_inj, Equiv.apply_eq_iff_eq] at ht
    exact ht
  by_cases hs : p.2 = r.2
  · rw [hs] at he
    have hxy : point e i p.1 = point e i r.1 := by
      cases h : r.2 <;> simpa [hop, h] using he
    have hpr : p = r := Prod.ext ((point_eq e i (hp.trans_le hk) (hr.trans_le hk)).mp hxy) hs
    simp [tieOK, hpr]
  rcases p with ⟨x,s⟩
  rcases r with ⟨y,t⟩
  rw [tieOK, Bool.or_eq_true]
  right
  rw [Bool.and_eq_true, bne_iff_ne]
  refine ⟨hs, ?_⟩
  cases s <;> cases t
  · exact (hs rfl).elim
  · exact tied_gap hn ho hk hg hr hp he.symm (ht ▸ hout)
  · exact tied_gap hn ho hk hg hp hr he hout
  · exact (hs rfl).elim

/-! Locality of the corner test. Only contacts on D carry an index that
`earlier` looks up in the profile. -/
private def Bounded (d : ℕ) : End → Prop
  | .D x => x ≤ d
  | _ => True

variable {d : ℕ} {h : Profile}

private theorem odd_congr (ha : Agree (d+1) g h) (s : Bool) {x y : ℕ} (hx : x ≤ d) (hy : y ≤ d) :
    dOdd g s x y = dOdd h s x y := by
  rw [dOdd, dOdd, ha x y (by omega) (by omega)]

private theorem less_congr (ha : Agree (d+1) g h) (s : Bool) {x y : ℕ} (hx : x ≤ d) (hy : y ≤ d) :
    dLess g s x y = dLess h s x y := by
  rw [dLess, dLess, odd_congr ha s (Nat.zero_le _) hx, odd_congr ha s hx hy,
    odd_congr ha s (Nat.zero_le _) hy]

private theorem next_congr (ha : Agree (d+1) g h) (p : Port) (hp : p.1 ≤ d) :
    nextD g d p = nextD h d p := by
  apply List.find?_congr
  intro y hy
  rw [ha p.1 y (by omega) (List.mem_range.mp hy)]

private theorem trace_local (hd : d % 2 = 1) (ha : Agree (d+1) g h) (s : Bool)
    (fuel : ℕ) (b : Bool) (x : ℕ) (hx : x ≤ d) :
    traceSym g d s fuel b x = traceSym h d s fuel b x ∧
    ∀ z, traceSym g d s fuel b x = some (some z) → Bounded d z := by
  induction fuel generalizing b x with
  | zero => simp [traceSym]
  | succ fuel ih =>
    cases b
    · simp only [traceSym]
      set y := if x % 2 = 0 then x+1 else x-1
      have hy : y ≤ d := by unfold y; split <;> omega
      rw [less_congr ha s (le_refl d) hy]
      split
      · simp
      split
      · simp [Bounded, hy]
      exact ih true y hy
    · simp only [traceSym, ← odd_congr ha s (Nat.zero_le _) hx]
      set p : Port := (x, s != dOdd g s 0 x)
      rw [← next_congr ha p hx]
      cases hnxt : nextD g d p with
      | none => simp [Bounded]
      | some y =>
        have hy := List.mem_range.mp (List.mem_of_find?_eq_some hnxt)
        dsimp only
        split
        · simp
        exact ih false y (by omega)

private theorem collect {α β : Type} {f f' : α → Option β} {l : List α} {P : β → Prop}
    (hf : ∀ a ∈ l, f a = f' a ∧ ∀ b, f a = some b → P b) :
    l.mapM f = l.mapM f' ∧ ∀ bs, l.mapM f = some bs → ∀ b ∈ bs, P b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨⟨he,hp⟩,ht⟩ := List.forall_mem_cons.mp hf
    obtain ⟨hl,hs⟩ := ih ht
    constructor
    · rw [List.mapM_cons, List.mapM_cons, he, hl]
    intro bs hb
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hb
    obtain ⟨x,hx,xs,hxs,rfl⟩ := hb
    exact List.forall_mem_cons.mpr ⟨hp x hx, hs xs hxs⟩

private theorem marks_local (hd : d % 2 = 1) (ha : Agree (d+1) g h) :
    marks g d = marks h d ∧ ∀ ms, marks g d = some ms →
      ∀ p ∈ ms, Bounded d p.1 ∧ Bounded d p.2 := by
  let s := forward (g 0 d)
  let starts := [(false,0), (false,d), (true,d), (true,0)]
  let run (f : Profile) (p : Bool × ℕ) := traceSym f d s 10 p.1 p.2
  have ht := collect (l := starts) (f := run g) (f' := run h)
      (P := fun m => ∀ z, m = some z → Bounded d z) (by
    intro p hp
    have hx : p.2 ≤ d := by
      simp only [starts, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨he,hb⟩ := trace_local hd ha s 10 p.1 p.2 hx
    refine ⟨he, ?_⟩
    rintro m hm z rfl
    exact hb z hm)
  constructor
  · simp only [marks, ← ha 0 d (by omega) (by omega)]
    congr 1
    exact ht.1
  intro ms hm p hp
  obtain ⟨ends,he,hm⟩ := Option.bind_eq_some_iff.mp hm
  cases Option.some.inj hm
  obtain ⟨⟨m,j⟩,hj,hp⟩ := List.mem_filterMap.mp hp
  have hmem : m ∈ ends := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
  cases m with
  | none => contradiction
  | some z =>
    cases Option.some.inj hp
    exact ⟨trivial, ht.2 ends he _ hmem z rfl⟩

private theorem wins_congr (lt lt' : End → End → Bool)
    (he : ∀ x y, Bounded d x → Bounded d y → lt x y = lt' x y)
    (ms : List (End × End)) (hm : ∀ p ∈ ms, Bounded d p.1 ∧ Bounded d p.2) :
    wins lt ms = wins lt' ms := by
  have hc (p q : End × End) (hp : Bounded d p.1 ∧ Bounded d p.2)
      (hq : Bounded d q.1 ∧ Bounded d q.2) : crosses lt p q = crosses lt' p q := by
    simp only [crosses, he _ _ hp.1 hq.1, he _ _ hp.1 hq.2, he _ _ hp.2 hq.1, he _ _ hp.2 hq.2,
      he _ _ hq.1 hp.1, he _ _ hq.1 hp.2, he _ _ hq.2 hp.1, he _ _ hq.2 hp.2]
  match ms with
  | [] | [_] | [_,_,_] | _::_::_::_::_::_ => rfl
  | [a,b] => exact hc a b (hm a (by simp)) (hm b (by simp))
  | [a,b,c,u] =>
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hc' := hm c (by simp)
    have hu := hm u (by simp)
    rw [wins, wins, hc a b ha hb, hc c u hc' hu, hc a c ha hc', hc b u hb hu,
      hc a u ha hu, hc b c hb hc']

private theorem trial_local (hd : d % 2 = 1) (ha : Agree (d+1) g h) (lt : Port → Port → Bool) :
    trial g d lt = trial h d lt := by
  obtain ⟨he,hb⟩ := marks_local hd ha
  rw [trial, trial, ← ha 0 d (by omega) (by omega), ← he]
  cases hm : marks g d with
  | none => rfl
  | some ms =>
    refine wins_congr _ _ ?_ ms (hb ms hm)
    intro x y hx hy
    cases x <;> cases y <;> first | rfl | exact less_congr ha _ hx hy

/-! Change the C origin for both the profile and the exterior comparisons. -/
private theorem slide (hg : Agree k g (profile e i)) {a : ℕ} (had : a+d < k) :
    Agree (d+1) (interval g a) (profile e (i + Fin.ofNat n a)) := by
  intro x y hx hy
  rw [interval, hg (a+x) (a+y) (by omega) (by omega)]
  simp only [profile, ofNatAdd, add_assoc]

private theorem rank_shift (e : Equiv.Perm (Fin n)) (i : Fin n) {a : ℕ} (ha : a < n) (p : Port) :
    rank e (i+Fin.ofNat n a) p = if rebased (rank e i) a p < a then n-a+rebased (rank e i) a p
      else rebased (rank e i) a p-a := by
  simp only [rank, rebased, ofNatAdd, add_assoc]
  rw [← sub_sub, valSub, Fin.val_ofNat, Nat.mod_eq_of_lt ha]

private theorem rotate (e : Equiv.Perm (Fin n)) (i : Fin n) {a : ℕ} (ha : a < n) :
    rotLT (rank e i) a = fun p r => decide
      (rank e (i+Fin.ofNat n a) p < rank e (i+Fin.ofNat n a) r) := by
  funext p r
  rw [rank_shift e i ha, rank_shift e i ha]
  have hp : rebased (rank e i) a p < n := Fin.isLt _
  have hr : rebased (rank e i) a r < n := Fin.isLt _
  by_cases hx : rebased (rank e i) a p < a <;> by_cases hy : rebased (rank e i) a r < a <;>
    simp [rotLT, hx, hy] <;> omega

end Geometry
open BF.Geometry

theorem geometry {n : ℕ} [NeZero n] (hn : 5 ≤ n) (ho : n % 2 = 1) (e : Equiv.Perm (Fin n))
    (ha : Avoids e) (i : Fin n) (k : ℕ) (hk : k ≤ n) (g : Profile) (hg : Agree k g (profile e i)) :
    Shape k g ∧ Local k g (rank e i) := by
  refine ⟨shape (by omega) ho hk hg, ?_, tie hn ho hk hg, ?_⟩
  · intro p hp y hy
    rw [hg p.1 y hp hy, rank_eq e i p (hy.trans_le hk)]
    exact step_unit (by omega) _ _ _
  · intro a d had hd
    have hodd : d % 2 = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> decide
    rw [trial_local hodd (slide hg had), rotate e i (show a < n by omega)]
    exact ha _ _ (by omega) hd

theorem noUnit {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ho : n % 2 = 1) (e : Equiv.Perm (Fin n))
    (ha : Avoids e) (i : Fin n) : profile e i 0 1 ∈ [2,3] := by
  have hs := shape hn ho (show 2 ≤ n by omega) (g := profile e i) (e := e) (i := i)
    (fun _ _ _ _ => rfl)
  obtain ⟨ht,hr⟩ := hs.tags 0 1 (by decide) (by decide)
  let adjacent (t : ℕ) : Profile := fun x y => if x = y then 0 else if x = 0 then t else revTag t
  have hag : Agree (1+1) (profile e i) (adjacent (profile e i 0 1)) := by
    intro x y hx hy
    interval_cases x <;> interval_cases y
    · exact hs.diag 0 (by decide)
    · rfl
    · exact hr
    · exact hs.diag 1 (by decide)
  have hf := ha i 1 (by omega) (by simp)
  rw [trial_local (by decide) hag] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
  rcases ht with ht | ht | ht | ht
  · have pass (lt : Port → Port → Bool) : trial (adjacent 1) 1 lt = true := by
      unfold adjacent
      rfl
    rw [ht, pass] at hf
    contradiction
  · exact Or.inl ht
  · exact Or.inr ht
  · have pass (lt : Port → Port → Bool) : trial (adjacent 4) 1 lt = true := by
      unfold adjacent
      rfl
    rw [ht, pass] at hf
    contradiction

end BF
