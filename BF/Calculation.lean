import BF.Certificate

/-! Lift the finite, kernel-checked certificate to the actual cyclic windows. -/
namespace BF
open Cert

/-- At every start of a hypothetical failing instance, the four leading
names force the progress inequalities, with one common orientation. -/
theorem windowCalculation {n : ℕ} [NeZero n] (hn : 5 ≤ n) (ho : n % 2 = 1)
    (e : Equiv.Perm (Fin n)) (ha : Avoids e) :
    ∀ i, Progress (profile e i) (rank e i) := by
  have h2 : 2 ≤ n ∧ Occurs e 2 t2 := ⟨by omega, initial_sound e (by omega) ho ha seed⟩
  have h3 := advance e hn ho ha (by decide) (by decide) layer2 h2
  have h4 := advance e hn ho ha (by decide) (by decide) layer3 h3
  have h5 := advance e hn ho ha (by decide) (by decide) layer4 h4
  have h6 := advance e hn ho ha (by decide) (by decide) layer5 h5
  have h7 := advance e hn ho ha (by decide) (by decide) layer6 h6
  have h8 := advance e hn ho ha (by decide) (by decide) layer7 h7
  have h9 := advance e hn ho ha (by decide) (by decide) layer8 h8
  have h10 := advance e hn ho ha (by decide) (by decide) layer9 h9
  have h11 := advance e hn ho ha (by decide) (by decide) layer10 h10
  exact finish e hn ho ha terminal h11

end BF
