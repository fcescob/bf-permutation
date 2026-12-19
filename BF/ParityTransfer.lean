import BF.Core

/-! Parity for a fixed choice of smoothings. All counts take values in `Bit`. -/
namespace BF.Parity

variable {I O A B : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Sum of the alternating forms at one half of the marks. -/
def form (x y : A → Colour) : Bit := ∑ i, det (x i) (y i)

/-- Cycle the three nonzero columns. -/
def rot (v : Colour) : Colour := (v.2, v.1 + v.2)

def weight (v : Colour) : Bit := if v = 0 then 0 else 1

theorem rot_det : ∀ v, weight v ≠ 0 → det v (rot v) = 1 := by decide

private theorem weight_sum : ∑ v, weight v = 1 := by decide

private theorem first_moment : ∀ z, ∑ v, weight v * det z v = 0 := by decide

private theorem local_moment : ∀ z w,
    (∑ v, weight v * (det z v * det w (rot v))) +
    (∑ v, weight v * (det w v * det z (rot v))) = det z w := by decide

/-- Independent columns: off the diagonal one factor has zero mean. -/
private theorem two_columns (i j : A) (f g : Colour → Bit)
    (hf : ∑ v, weight v * f v = 0) :
    ∑ x : A → Colour, (∏ k, weight (x k)) * (f (x i) * g (x j)) =
      if j = i then ∑ v, weight v * (f v * g v) else 0 := by
  let d (k : A) (v : Colour) :=
    weight v * ((if k = i then f v else 1) * (if k = j then g v else 1))
  have factor : ∑ x : A → Colour, (∏ k, weight (x k)) * (f (x i) * g (x j)) =
      ∏ k, ∑ v, d k v := by
    rw [Fintype.prod_sum]
    simp only [d, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rw [factor]
  split
  · rename_i h
    subst j
    rw [Finset.prod_eq_single i]
    · simp [d]
    · intro k _ hki
      simp [d, hki, weight_sum]
    · simp
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [d, Ne.symm h, hf])

private theorem product_moment (z w : A → Colour) :
    ∑ x : A → Colour, (∏ i, weight (x i)) * (form z x * form w (rot ∘ x)) =
    ∑ i, ∑ v, weight v * (det (z i) v * det (w i) (rot v)) := by
  simp_rw [form, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have h (j : A) := two_columns i j (det (z i)) (fun v => det (w j) (rot v))
    (first_moment (z i))
  simp only [h, Fintype.sum_ite_eq']

/-- The matrix of bracket sums over the restricted inputs is the original form. -/
private theorem moment (z w : A → Colour) :
    ∑ x : A → Colour, (∏ i, weight (x i)) *
      (form z x * form w (rot ∘ x) + form w x * form z (rot ∘ x)) = form z w := by
  simp only [mul_add, Finset.sum_add_distrib, product_moment]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => local_moment (z i) (w i)

private theorem form_single (i : A) (v : Colour) (x : A → Colour) :
    form (Pi.single i v) x = det v (x i) := by
  unfold form
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji, det]
  · simp

private theorem form_ext {x y : A → Colour} (h : ∀ t, form t x = form t y) : x = y := by
  funext i
  have p := h (Pi.single i (0, 1))
  have q := h (Pi.single i (1, 0))
  simp [form_single, det] at p q
  exact Prod.ext p q

/-- Pull the two tests at `b` back through the isometry, then take their moment. -/
private theorem transfer (S : (A → Colour) → (B → Colour))
    (hc : Fintype.card A = Fintype.card B)
    (hs : ∀ u v, form (S u) (S v) = form u v) (b : B) :
    ∑ x : A → Colour, (∏ i, weight (x i)) * det (S x b) (S (rot ∘ x) b) = 1 := by
  have hinj : Function.Injective S := by
    intro x y he
    apply form_ext
    intro t
    rw [← hs, ← hs t y, he]
  have hsurj := ((Fintype.bijective_iff_injective_and_card S).2
    ⟨hinj, by simp only [Fintype.card_fun, hc]⟩).2
  obtain ⟨z, hz⟩ := hsurj (Pi.single b (0, 1))
  obtain ⟨w, hw⟩ := hsurj (Pi.single b (1, 0))
  have hz' (x) : form z x = (S x b).1 := by rw [← hs, hz, form_single]; simp [det]
  have hw' (x) : form w x = (S x b).2 := by rw [← hs, hw, form_single]; simp [det]
  have m := moment z w
  simp only [hz', hw', hw, Pi.single_eq_same] at m
  exact m

/-- Cancellation along a nonzero binary direction. -/
theorem shift_zero {f : (I → Bit) → Bit} (t : I → Bit) (ht : t ≠ 0)
    (h : ∀ x, f (x + t) = f x) : ∑ x, f x = 0 := by
  refine Finset.sum_involution (fun x _ => x + t) ?_ ?_ (by simp) ?_
  · intro x _
    rw [h, CharTwo.add_self_eq_zero]
  · intro x _ _
    exact fun e => ht (add_left_cancel (e.trans (add_zero x).symm))
  · intro x _
    rw [add_assoc, show t + t = 0 by funext i; exact CharTwo.add_self_eq_zero (t i), add_zero]

private theorem det_add_left (x y z : Colour) : det (x + y) z = det x z + det y z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring

private theorem det_add_right (x y z : Colour) : det x (y + z) = det x y + det x z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring

private theorem det_self : ∀ x, det x x = 0 := by decide

omit [Fintype B] [DecidableEq B] in
/-- The first difference along `t` in the first bit is invariant under the
same shift in the second bit. This sums the four-point orbits without division. -/
private theorem singular {W : Type} [AddCommMonoid W] [Module Bit W]
    (G : (I → Bit) →ₗ[Bit] W) (w : W → W → Bit) (Y : (I → Bit) →ₗ[Bit] (B → Colour))
    (b : B) (t : I → Bit) (ht : t ≠ 0) (hg : G t = 0) :
    ∑ x, ∑ y, w (G x) (G y) * det (Y x b) (Y y b) = 0 := by
  apply shift_zero t ht
  intro x
  have d : ∑ y, w (G x) (G y) * det (Y t b) (Y y b) = 0 := by
    apply shift_zero t ht
    intro y
    rw [map_add, hg, add_zero, map_add, Pi.add_apply, det_add_right, det_self, add_zero]
  simp only [map_add, hg, add_zero, Pi.add_apply, det_add_left, mul_add,
    Finset.sum_add_distrib, d]

/-- One bit of constraint per ordinary chord, both readings per A-chord. -/
abbrev Frame (O A : Type) := (O → Bit) × (A → Colour)

def allowed (p q : Frame O A) : Bit :=
  if q = (0, rot ∘ p.2) then
    if p.1 = 0 then ∏ i, weight (p.2 i) else 0
  else 0

private theorem reindex₂ {X W : Type} [Fintype X] [Fintype W]
    (e : X ≃ W) (f : X → X → Bit) :
    ∑ x, ∑ y, f x y = ∑ p, ∑ q, f (e.symm p) (e.symm q) := by
  rw [← e.symm.sum_comp (fun x => ∑ y, f x y)]
  exact Finset.sum_congr rfl fun p _ => (e.symm.sum_comp (f (e.symm p))).symm

/-- For one smoothing the restricted colour count equals the binary kernel count. -/
theorem smoothed (G : (I → Bit) →ₗ[Bit] Frame O A)
    (Y : (I → Bit) →ₗ[Bit] (B → Colour)) (b : B)
    (hc : Fintype.card A = Fintype.card B)
    (hd : Fintype.card (I → Bit) = Fintype.card (Frame O A))
    (hs : ∀ x y, (G x).1 = 0 → (G y).1 = 0 →
      form (Y x) (Y y) = form (G x).2 (G y).2) :
    ∑ x, ∑ y, allowed (G x) (G y) * det (Y x b) (Y y b) =
    ∑ x, if G x = 0 then (1 : Bit) else 0 := by
  by_cases hinj : Function.Injective G
  · let e := Equiv.ofBijective G ((Fintype.bijective_iff_injective_and_card G).2 ⟨hinj, hd⟩)
    have he (p) : G (e.symm p) = p := e.apply_symm_apply p
    let S (x : A → Colour) := Y (e.symm (0, x))
    have hiso (x y) : form (S x) (S y) = form x y := by
      have h := hs (e.symm (0, x)) (e.symm (0, y))
      rw [he, he] at h
      exact h rfl rfl
    rw [reindex₂ e, ← e.symm.sum_comp (fun x => if G x = 0 then (1 : Bit) else 0)]
    simp only [he, allowed, ite_mul, zero_mul, Fintype.sum_ite_eq']
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
    exact transfer S hc hiso b
  · rw [injective_iff_map_eq_zero] at hinj
    push Not at hinj
    obtain ⟨t, hg, ht⟩ := hinj
    rw [singular G allowed Y b t ht hg]
    symm
    apply shift_zero t ht
    intro x
    rw [map_add, hg, add_zero]

end BF.Parity
