import BF.Window

/-!
# Overlapping windows

A board stores pair types, not gap lengths. This avoids normalizing the
direction after a slide: both orientations are kept. Once the two overlapping
boards are fixed only the comparison of the two extreme names is missing.
We need only *necessary* conditions at every deletion, never a realization
algorithm for arbitrary surviving boards.
-/
namespace BF.Slide

abbrev Board := List (List ℕ)

def tab (k : ℕ) (g : Profile) : Board :=
  (List.range k).map fun x => (List.range k).map fun y => g x y

def get (t : Board) : Profile := fun x y => ((t[x]?).getD [])[y]?.getD 0

theorem tab_get (k : ℕ) (g : Profile) : Agree k (get (tab k g)) g := by
  intro x y hx hy
  simp [get, tab, hx, hy]

theorem tab_congr {k : ℕ} {g h : Profile} (he : Agree k g h) : tab k g = tab k h := by
  apply List.map_congr_left
  intro x hx
  apply List.map_congr_left
  intro y hy
  exact he x y (List.mem_range.mp hx) (List.mem_range.mp hy)

def before (k : ℕ) (t : Board) := tab k (get t)
def after (k : ℕ) (t : Board) := tab k (interval (get t) 1)

theorem before_tab {k m : ℕ} (h : k ≤ m) (g : Profile) :
    before k (tab m g) = tab k g := by
  apply tab_congr
  exact fun x y hx hy => tab_get m g x y (hx.trans_le h) (hy.trans_le h)

theorem after_tab {k m : ℕ} (h : k < m) (g : Profile) :
    after k (tab m g) = tab k (interval g 1) := by
  apply tab_congr
  intro x y hx hy
  exact tab_get m g (1+x) (1+y) (by omega) (by omega)

def glue (k : ℕ) (l r : Board) (tag : ℕ) : Board :=
  tab (k+1) fun x y =>
    if x < k && y < k then get l x y
    else if x = 0 then tag
    else if y = 0 then revTag tag
    else get r (x-1) (y-1)

theorem glue_tab {k : ℕ} (hk : 0 < k) {g : Profile} (hs : Shape (k+1) g) :
    glue k (tab k g) (tab k (interval g 1)) (g 0 k) = tab (k+1) g := by
  apply tab_congr
  intro x y hx hy
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · rename_i h; exact tab_get k g x y h.1 h.2
  · split
    · have : y = k := by omega
      subst_vars
      rfl
    · split
      · have : x = k := by omega
        subst x y
        exact (hs.tags 0 k hk (by omega)).2.symm
      · rw [tab_get k (interval g 1) _ _ (by omega) (by omega)]
        unfold interval
        rw [show 1+(x-1) = x by omega, show 1+(y-1) = y by omega]

/-- The order read from the parity bits must be transitive, and a unit
step may have no other recorded point strictly inside it. -/
def coherent (k : ℕ) (g : Profile) : Bool :=
  let ns := List.range k
  ns.all fun x => ns.all fun y =>
    (!(g x y == 1) || ns.all fun z => x == z || !around g x z y) &&
    (!around g 0 x y || ns.all fun z => !around g 0 y z || around g 0 x z)

theorem coherent_sound {k : ℕ} {g : Profile} (hs : Shape k g) : coherent k g = true := by
  simp only [coherent, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  intro x hx y hy
  constructor
  · by_cases h : g x y = 1
    · right; intro z hz
      exact or_iff_not_imp_left.mpr fun hn => hs.unit x y z hx hy hz hn h
    · left; simp [h]
  · cases h : around g 0 x y with
    | false => exact Or.inl rfl
    | true =>
      right; intro z hz
      cases h' : around g 0 y z with
      | false => exact Or.inl rfl
      | true => exact Or.inr (hs.trans x y z hx hy hz h h')

structure Arrow where
  src : Board
  dst : Board
  board : Board

def extend (keep : ℕ → Profile → Bool) (k : ℕ) (ts : List Board) : List Arrow :=
  let heads := ts.map fun t => (t, before (k-1) t)
  ts.flatMap fun l =>
    let tail := after (k-1) l
    heads.flatMap fun (r,head) =>
      if tail == head then
        [1,2,3,4].filterMap fun v =>
          let b := glue k l r v
          if coherent (k+1) (get b) && keep (k+1) (get b) then some ⟨l,r,b⟩ else none
      else []

def peel (as : List Arrow) := as.filter fun a =>
  (as.any fun b => b.dst == a.src) && (as.any fun b => b.src == a.dst)

def strip : ℕ → List Arrow → List Arrow
  | 0, as => as
  | fuel+1, as =>
    let bs := peel as
    if bs.length = as.length then as else strip fuel bs

def slide (keep : ℕ → Profile → Bool) (k : ℕ) (ts : List Board) : List Board :=
  let as := extend keep k ts
  (strip as.length as).map Arrow.board

def start : List Board := [[[0,2],[3,0]], [[0,3],[2,0]]]

/-- Some recorded point has its immediate successor outside this window. -/
def room (k : ℕ) (b : Board) := (List.range k).any fun x =>
  (List.range k).all fun y => get b x y != 1

def run (keep final : ℕ → Profile → Bool) : ℕ → ℕ → List Board → Bool
  | 0, k, ts => ts.all fun t => final k (get t)
  | fuel+1, k, ts => ts.all (room k) && run keep final fuel (k+1) (slide keep k ts)

section Soundness
variable {n : ℕ} [NeZero n] (e : Equiv.Perm (Fin n))

theorem shift (i : Fin n) : interval (profile e i) 1 = profile e (i+1) := by
  funext x y
  have addOne (u : ℕ) : Fin.ofNat n (1+u) = 1 + Fin.ofNat n u := by
    ext
    simp only [Fin.ofNat, Fin.val_add, Fin.val_one']
    rw [← Nat.add_mod]
  simp only [interval, profile, addOne, add_assoc]

def occurs (k : ℕ) (ts : List Board) := ∀ i, tab k (profile e i) ∈ ts

def edge (k : ℕ) (i : Fin n) : Arrow :=
  ⟨tab k (profile e i), tab k (profile e (i+1)), tab (k+1) (profile e i)⟩

/-- A counterexample is a closed walk, so none of its arrows is ever peeled. -/
theorem strip_sound {k : ℕ} (fuel : ℕ) (as : List Arrow)
    (h : ∀ i, edge e k i ∈ as) : ∀ i, edge e k i ∈ strip fuel as := by
  induction fuel generalizing as with
  | zero => exact h
  | succ f ih =>
    rw [strip]
    split
    · exact h
    · apply ih
      intro i
      simp only [peel, List.mem_filter, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
      exact ⟨h i, ⟨edge e k (i-1), h _, by simp [edge]⟩, ⟨edge e k (i+1), h _, rfl⟩⟩

variable (geom : ∀ (i : Fin n) (k : ℕ), k ≤ n → ∀ g, Agree k g (profile e i) →
  Shape k g ∧ Local k g (rank e i))
include geom

theorem start_sound (hn : 2 ≤ n) (hu : ∀ i, profile e i 0 1 ∈ [2,3]) : occurs e 2 start := by
  intro i
  have hs := (geom i 2 hn _ (fun _ _ _ _ => rfl)).1
  have hre := (hs.tags 0 1 (by decide) (by decide)).2
  have ht : tab 2 (profile e i) = [[0,profile e i 0 1],[revTag (profile e i 0 1),0]] := by
    change [[profile e i 0 0,profile e i 0 1],[profile e i 1 0,profile e i 1 1]] = _
    rw [hs.diag 0 (by decide), hs.diag 1 (by decide), hre]
  rw [ht]
  rcases List.mem_cons.mp (hu i) with h | h
  · rw [h]; decide
  · rw [List.mem_singleton.mp h]; decide

theorem enough {k : ℕ} {ts : List Board} (hk : k ≤ n) (h : occurs e k ts)
    (hr : ts.all (room k) = true) : k < n := by
  let t := tab k (profile e 0)
  have hl := (geom 0 k hk (get t) (tab_get k _)).2
  have ht := List.all_eq_true.mp hr t (h 0)
  simp only [room, List.any_eq_true, List.mem_range, List.all_eq_true] at ht
  obtain ⟨x,hx,ho⟩ := ht
  let p : Port := (x,true)
  have hp : rank e 0 p < n := Fin.isLt _
  by_contra! hle
  have gy := (hl.known p hx (rank e 0 p) (by omega)).mp rfl
  have notUnit := ho (rank e 0 p) (by omega)
  simp [unitAt, p] at gy
  simp [p, gy] at notUnit

variable {keep : ℕ → Profile → Bool}
  (sound : ∀ {k g q}, Local k g q → keep k g = true)
include sound

theorem extend_sound {k : ℕ} {ts : List Board} (hk : 0 < k) (hle : k+1 ≤ n)
    (h : occurs e k ts) (i : Fin n) : edge e k i ∈ extend keep k ts := by
  let g := profile e i
  let l := tab k g
  let r := tab k (profile e (i+1))
  have he : after (k-1) l = before (k-1) r := by
    unfold l r g
    rw [after_tab (by omega), before_tab (by omega), shift]
  have hshape := (geom i (k+1) hle g (fun _ _ _ _ => rfl)).1
  have glued : glue k l r (g 0 k) = tab (k+1) g := by
    unfold l r
    rw [← shift, glue_tab hk hshape]
  obtain ⟨hs,hl⟩ := geom i (k+1) hle _ (tab_get _ _)
  unfold extend
  refine List.mem_flatMap.mpr ⟨l, h i, ?_⟩
  refine List.mem_flatMap.mpr ⟨(r,before (k-1) r), List.mem_map.mpr ⟨r,h (i+1),rfl⟩, ?_⟩
  simp only [he, beq_self_eq_true, ↓reduceIte]
  apply List.mem_filterMap.mpr
  refine ⟨g 0 k, (hshape.tags 0 k hk (by omega)).1, ?_⟩
  simp only [glued, g, coherent_sound hs, sound hl, Bool.and_self, ↓reduceIte]
  rfl

theorem run_sound {final : ℕ → Profile → Bool}
    (last : ∀ {k g q}, Local k g q → final k g = true → Progress g q)
    (fuel k : ℕ) (ts : List Board) (hk : 2 ≤ k) (hle : k ≤ n) (h : occurs e k ts)
    (hsize : 3 ≤ k+fuel)
    (ht : run keep final fuel k ts = true) : ∀ i, Progress (profile e i) (rank e i) := by
  induction fuel generalizing k ts with
  | zero =>
    intro i
    have hl := (geom i k hle _ (tab_get _ _)).2
    have hp := last hl (List.all_eq_true.mp ht _ (h i))
    unfold Progress at hp ⊢
    rw [tab_get k _ 0 1 (by omega) (by omega)] at hp
    rw [tab_get k _ 1 2 (by omega) (by omega)] at hp
    exact hp
  | succ f ih =>
    rw [run, Bool.and_eq_true] at ht
    have hs := enough e geom hle h ht.1
    apply ih (k+1) (slide keep k ts) (by omega) hs _ (by omega) ht.2
    intro i
    exact List.mem_map.mpr ⟨edge e k i,
      strip_sound e _ _ (extend_sound e geom sound (by omega) hs h) i, rfl⟩

end Soundness
end BF.Slide
