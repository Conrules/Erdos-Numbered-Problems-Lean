import ErdosGraph3.GapRamseySubset

/-!
# A weighted form of the binomial bound

Use weights p and 1/p on the two sides of the Ramsey
recursion. These are the initial values for the estimate
relative to a marked blue clique.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

lemma combine (q : 0 < p) (m n : ℕ) :
    (1+p)^m * (1+p⁻¹)^(n+1) + (1+p)^(m+1) * (1+p⁻¹)^n =
      (1+p)^(m+1) * (1+p⁻¹)^(n+1) := by
  rw [pow_succ,pow_succ]
  field_simp
  ring

theorem tilted_choose (q : 0 < p) (m n : ℕ) :
    ((m+n).choose m:ℝ) ≤ (1+p)^m * (1+p⁻¹)^n := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul]
    exact one_le_pow₀ (by simp [q.le])
  | succ m ih =>
    induction n with
    | zero =>
      simp only [Nat.add_zero,Nat.choose_self,Nat.cast_one,pow_zero,mul_one]
      exact one_le_pow₀ (by simp [q.le])
    | succ n jh =>
      rw [show m+1+(n+1) = m+1+n+1 by omega,Nat.choose_succ_succ,Nat.cast_add,
        ←combine q]
      exact add_le_add (by rw [show m+1+n = m+(n+1) by omega];exact ih _) jh
#print axioms combine
#print axioms tilted_choose
end RamseyGaps.Trace
