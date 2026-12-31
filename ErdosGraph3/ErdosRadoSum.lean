import ErdosGraph3.ErdosRadoRaise

/-!
# Compressing the Erdős–Rado sum

The first r terms cost one each. From index r onward the terms
at least double. Starting at index r+1 absorbs the initial cost
and the extra tail vertex into a single power of two.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

variable {i j k m n r : ℕ}

lemma initial (r : ℕ) : bill r r = r := by
  have h : ∀ i ∈ range r, (2:ℕ)^(i.choose r) = 1 := fun i e => by
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp e),pow_zero]
  rw [bill,sum_congr rfl h,sum_const,card_range,smul_eq_mul,mul_one]

lemma room (r : ℕ) (p : 0 < r) : r + 3 ≤ 2^(r+1) := by
  induction r,p using Nat.le_induction with
  | base => decide
  | succ i h ih =>
    rw [pow_succ]
    omega

lemma increase (p : 0 < r) (h : r ≤ n) :
    2 * (2:ℕ)^(n.choose r) ≤ 2^((n+1).choose r) := by
  rw [←pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [Nat.choose_succ_succ]
  have j : 0 < n.choose t := Nat.choose_pos (by omega)
  omega

theorem sum_bound (p : 0 < r) (h : r+1 ≤ n) :
    bill r n + 1 ≤ 2^(n.choose r) := by
  induction n,h using Nat.le_induction with
  | base =>
    rw [bill_step,initial,Nat.choose_self,pow_one,Nat.choose_succ_self_right]
    exact room r p
  | succ n h ih =>
    rw [bill_step]
    exact (show bill r n + 2^(n.choose r)+1 ≤ 2 * 2^(n.choose r) by omega).trans
      (increase p (by omega))

theorem last_term (p : 0 < r) (h : r+1 ≤ n) :
    bill r (n+1) + 1 ≤ 2^(n.choose r+1) := by
  rw [bill_step,pow_succ]
  have := sum_bound p h
  omega

#print axioms sum_bound
#print axioms last_term
end Bounds562.Rado
