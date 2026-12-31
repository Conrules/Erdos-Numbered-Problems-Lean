import ErdosGraph3.SkewEntropyMode

/-!
# A lower estimate for the binomial coefficient

A modal term has probability at least 1/(t+1). Relate the
probability of one configuration to binary entropy.
-/

noncomputable section
namespace Bounds563.Entropy
open Finset Real Filter Bounds563 Bounds563.Select
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

lemma largest (h : 0 < p) (q : p < 1) (v : j ≤ t) :
    weight t p j ≤ weight t p (mode t p) := by
  rcases le_total j (mode t p) with u|u
  · suffices ∀ i, j ≤ i → i ≤ mode t p → weight t p j ≤ weight t p i from
      this _ u le_rfl
    intro i a b
    induction i, a using Nat.le_induction with
    | base => exact le_rfl
    | succ i a ih => exact (ih (by omega)).trans (left h q b)
  induction j, u using Nat.le_induction with
  | base => exact le_rfl
  | succ j u ih => exact (right h q u v).trans (ih (by omega))

lemma atom (t : ℕ) (h : 0 < p) (q : p < 1) :
    1 ≤ ((t:ℝ)+1) * weight t p (mode t p) := by
  have f := sum_le_sum (s := range (t+1))
    fun _ i => largest h q (Nat.le_of_lt_succ (mem_range.mp i))
  rw [total,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at f
  exact f

lemma log_form (p : ℝ) :
    binEntropy p = -p * log p - (1-p) * log (1-p) := by
  simp only [binEntropy,log_inv]
  ring

lemma term_cost (h : 0 < p) (q : p ≤ 1/2) (l : j ≤ t)
    (v : ((t:ℝ)+1)*p < j+1) :
    log (p^j * (1-p)^(t-j)) ≤ -(t:ℝ)*binEntropy p - log p := by
  have f : 0 < 1-p := by linarith
  have s := log_le_log h (show p ≤ 1-p by linarith)
  have r := log_nonpos f.le (by linarith)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub l,log_form]
  linarith only [mul_le_mul_of_nonneg_right (show (t:ℝ)*p-1 ≤ j by linarith)
    (sub_nonneg.mpr s),r]
#print axioms largest
#print axioms atom
#print axioms log_form
#print axioms term_cost
end Bounds563.Entropy
