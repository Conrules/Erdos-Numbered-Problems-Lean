import ErdosGraph3.BoxRapid
import ErdosGraph3.BoxTerminal

/-!
# A vanishing fraction of the ordinary dimension

Up to a threshold M use the ordinary splitting recurrence.
Beyond M use the terminal expansion with t main bits. Instead
of summing a separate error for every root-to-leaf path, charge
at most 5tn to each coordinate of the process stopped at M.

For any fixed A the resulting dimension d satisfies A d ≤ Z(n,1)
for all sufficiently large n. The proof does not require estimates
for the binary partition function.
-/

namespace Bounds609.Box

variable {n M t m : ℕ}

theorem charge (ht : 5 ≤ t) (hn : 2*t ≤ n) (hM : M ≤ n)
    (hs : (t+3)*(n-2*M) ≤ n) (hm : 0 < m) :
    ∃ d, Lift n m d ∧ t*d ≤ Z n m + 5*t*n*Z M m := by
  induction h : M-m using Nat.strong_induction_on generalizing m with
  | h k ih =>
    rcases le_or_gt M m with he|he
    · have hw := (Nat.mul_le_mul_left (t+3) (show n-2*m ≤ n-2*M by omega)).trans hs
      obtain ⟨d,hd,hu⟩ := terminal ht hn hm hw
      refine ⟨d,hd,?_⟩
      rw [Z_stop he,mul_one]
      have hl := Nat.mul_le_mul_left t (show n-m ≤ n by omega)
      have hl' := Nat.mul_le_mul_left t (show 1 ≤ n by omega)
      linarith only [hu,hl,hl']
    obtain ⟨u,hu,h₁⟩ := ih (M-(m+1)) (by omega) (by omega) rfl
    obtain ⟨v,hv,h₂⟩ := ih (M-2*m) (by omega) (by omega) rfl
    refine ⟨u+v,Box.split hu hv,?_⟩
    rw [Z_eq hm (he.trans_le hM),Z_eq hm he]
    linarith only [h₁,h₂]

/-- A uniform saving over the number of coordinates used by Zhu. -/
theorem saving (A : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ d, Lift n 1 d ∧ A*d ≤ Z n 1 := by
  let t := 2*A+5
  have ht : 5 ≤ t := by unfold t; omega
  obtain ⟨N,hN⟩ := relative t (5*t)
  refine ⟨N+2*t,?_⟩
  intro n hn
  obtain ⟨M,_,hm,hs,hu⟩ := hN n (by omega)
  obtain ⟨d,hd,hc⟩ := charge ht (by omega) hm hs (by decide : 0 < 1)
  refine ⟨d,hd,?_⟩
  have ht' : 2*A*d ≤ t*d := Nat.mul_le_mul_right d (by unfold t; omega)
  linarith only [ht',hc,hu]

#print axioms charge
#print axioms saving
end Bounds609.Box
