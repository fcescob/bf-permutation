import BF.Geometry
import BF.Calculation
import BF.Global

/-! A counterexample to the short-pair test would survive every stage of
the finite calculation and force the forbidden progress inequalities. -/
namespace BF

/-- On every odd instance at least one of the tested pairs passes. -/
theorem shortTrial {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ho : n % 2 = 1)
    (e : Equiv.Perm (Fin n)) :
    ∃ (i : Fin n) (d : ℕ), d < n ∧ d ∈ [1,3,5,7] ∧
      trial (profile e i) d (fun p q => decide (rank e i p < rank e i q)) = true := by
  by_contra fail
  have ha : Avoids e := by
    intro i d hd hs
    exact Bool.eq_false_iff.mpr fun h => fail ⟨i,d,hd,hs,h⟩
  have hu := noUnit hn ho e ha
  have h5 : 5 ≤ n := by
    have h := hu 0
    unfold profile encode at h
    split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> omega
  have geo := geometry h5 ho e ha
  have initial := Slide.start_sound e geo (by omega) hu
  exact noProgress h5 ho e (Slide.run_sound e geo survives_sound advances_sound 9 2 Slide.start
    (by decide) (by omega) initial (by decide) windowCalculation)

end BF
