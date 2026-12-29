import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.LinearCombination

/-!
# A prime interval for the field construction in Erdős 766

We will prove that (540m,660m] contains a prime for all
large positive integers m. The input is the elementary
Chebyshev method. First write log(n!) as a sum over divisors
with an arbitrary common cutoff N ≥ n.
-/

noncomputable section
namespace Bounds766.Interval
open Finset Real Chebyshev Filter
open ArithmeticFunction hiding log id
open scoped Classical

variable {m n d N : ℕ}

def L (n : ℕ) : ℝ := log (n.factorial)

lemma L_succ (n : ℕ) : L (n+1) = L n + log (n+1:ℕ) := by
  rw [L, L, Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), add_comm]

lemma all_divisors (hn : n ≤ N) (np : 0 < n) :
    ((Ioc 0 N).filter fun d => d ∣ n) = n.divisors := by
  ext i
  rw [mem_filter,mem_Ioc,Nat.mem_divisors]
  exact ⟨fun t => ⟨t.2,np.ne'⟩,fun t =>
    ⟨⟨Nat.pos_of_dvd_of_pos t.1 np,(Nat.le_of_dvd np t.1).trans hn⟩,t.1⟩⟩

lemma step (n d : ℕ) :
    ((↑((n+1)/d):ℝ) * Λ d) = (↑(n/d):ℝ) * Λ d + if d ∣ n+1 then Λ d else 0 := by
  by_cases h : d ∣ n+1
  · rw [Nat.succ_div_of_dvd h, Nat.cast_add,Nat.cast_one,add_mul,one_mul,if_pos h]
  rw [Nat.succ_div_of_not_dvd h,if_neg h,add_zero]

theorem mass (hn : n ≤ N) :
    L n = ∑ d ∈ Ioc 0 N, (↑(n/d):ℝ) * Λ d := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    simp_rw [step]
    rw [sum_add_distrib, ← sum_filter, all_divisors hn (Nat.succ_pos n),
      vonMangoldt_sum, L_succ,ih (by omega)]

lemma psi_sum (hn : n ≤ N) :
    ψ n = ∑ d ∈ Ioc 0 N, if d ≤ n then Λ d else 0 := by
  rw [psi,Nat.floor_natCast,← sum_filter]
  congr 1
  ext x
  simp only [mem_filter,mem_Ioc]
  omega

#print axioms mass
#print axioms psi_sum
end Bounds766.Interval
