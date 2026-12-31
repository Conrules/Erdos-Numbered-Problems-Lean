import ErdosGraph3.GapDensityRows

/-!
# A finite lower envelope from k = 2

Combining the row colouring with Spencer's estimate
avoids an exceptional initial interval in the density
estimate for consecutive Ramsey numbers.
-/

noncomputable section
namespace RamseyGaps.Density
open Finset SimpleGraph Real Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

variable {c C : ℝ}

lemma start_bound (p : 1 ≤ n) (h : n+1 < 14) :
    (2:ℝ)^(((n:ℝ)+1)/2) ≤ (diag (n+1):ℝ) := by
  have e : (2:ℕ)^(n+1) ≤ (n^2+1)^2 := by
    have u : n ≤ 12 := by omega
    interval_cases n <;> norm_num
  have u : (2:ℝ)^(n+1) ≤ (diag (n+1):ℝ)^2 := by
    exact_mod_cast e.trans (Nat.pow_le_pow_left (quadratic n) 2)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rwa [←rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    ←Nat.cast_one (R := ℝ),←Nat.cast_add,rpow_natCast]

theorem exponential (p : 2 ≤ k) : (2:ℝ)^((k:ℝ)/2) ≤ (diag k:ℝ) := by
  rcases le_or_gt 14 k with e|e
  · exact (Spencer.over e).le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.cast_succ]
  exact start_bound (by omega) e

lemma logarithmic (p : 1 ≤ n) :
    ((n:ℝ)+1) * (log 2/2) ≤ log (diag (n+1)) := by
  have l := log_le_log (by positivity) (exponential (by omega : 2 ≤ n+1))
  rw [log_rpow (by norm_num),Nat.cast_add,Nat.cast_one] at l
  linarith only [l]
#print axioms exponential
#print axioms logarithmic
end RamseyGaps.Density
