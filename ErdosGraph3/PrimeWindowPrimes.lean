import ErdosGraph3.PrimeWindowMangoldt
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Removing higher powers uniformly up to the boundary

Extend the displacement to both sides of zero by taking
its nonnegative part in the error term. The M-test gives
a continuous remainder after removing all non-primes.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

open ArithmeticFunction.vonMangoldt

variable {q : ℕ} {a : ZMod q} {T u x d η : ℝ}

def leftover (a : ZMod q) (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  if n.Prime then 0 else modes a (max p.1 0) p.2 n

def majorant (a : ZMod q) (n : ℕ) :=
  (if n.Prime then 0 else residueClass a n) / n

lemma term_cont (a : ZMod q) (n : ℕ) : Continuous (leftover a n) := by
  unfold leftover
  by_cases h : n.Prime
  · simp only [if_pos h]
    exact continuous_const
  simp only [if_neg h,modes,posTerm]
  fun_prop

lemma envelope (a : ZMod q) (n : ℕ) (p : ℝ × ℝ) :
    ‖leftover a n p‖ ≤ majorant a n := by
  by_cases h : n.Prime
  · simp [leftover,majorant,h]
  simp only [leftover,majorant,if_neg h,modes_norm]
  exact posTerm_le a (le_max_right ..) _

def tail (a : ZMod q) (d t : ℝ) := ∑' n, leftover a n (d,t)

lemma tail_cont (a : ZMod q) : Continuous (Function.uncurry (tail a)) :=
  continuous_tsum (term_cont a) (summable_residueClass_non_primes_div a) (envelope a)

lemma tail_sum (a : ZMod q) (d t : ℝ) :
    HasSum (fun n => leftover a n (d,t)) (tail a d t) :=
  (Summable.of_norm_bounded (summable_residueClass_non_primes_div a)
    (fun n => envelope a n (d,t))).hasSum

def weight (a : ZMod q) (d : ℝ) (n : ℕ) :=
  if n.Prime then posTerm a d n else 0

lemma weight_nonneg (a : ZMod q) (d : ℝ) (n : ℕ) : 0 ≤ weight a d n := by
  unfold weight
  split
  · exact posTerm_nonneg a d n
  exact le_rfl

lemma weight_sum (a : ZMod q) (hd : 0 < d) : Summable (weight a d) := by
  apply Summable.of_nonneg_of_le (weight_nonneg a d) _ (posTerm_sum a hd)
  intro n
  unfold weight
  split
  · exact le_rfl
  exact posTerm_nonneg a d n

lemma positive_prime {n : ℕ} (pos : 0 < weight a d n) : n.Prime ∧ (n:ZMod q) = a := by
  by_cases h : n.Prime
  · refine ⟨h,?_⟩
    by_contra ne
    simp [weight,posTerm,residueClass,h,ne] at pos
  simp [weight,h] at pos

def primeSeries (a : ZMod q) (d t : ℝ) := fullSum a d t - tail a d t

lemma prime_sum (a : ZMod q) (hd : 0 < d) (t : ℝ) :
    HasSum (fun n : ℕ => ↑(weight a d n)*phase (-log n) t) (primeSeries a d t) := by
  have g : (fun n : ℕ => ↑(weight a d n)*phase (-log n) t) =
      fun n => modes a d t n - leftover a n (d,t) := by
    funext n
    by_cases h : n.Prime <;> simp [weight,modes,leftover,h,max_eq_left hd.le]
  rw [g]
  exact (full_hasSum a hd t).sub (tail_sum a d t)

#print axioms tail_cont
#print axioms positive_prime
#print axioms prime_sum
end Bounds766.PrimeWindow
