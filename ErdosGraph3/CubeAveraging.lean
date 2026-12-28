import ErdosGraph3.LineLaw
import Mathlib.Tactic.Ring

/-!
# Averaging linear and pair statistics over coordinate sets

Deleting one axis preserves a singleton in r−1 deletions and a
pair of distinct axes in r−2 deletions. Repeated deletion gives
the exact (m−1)/(r−1) factor for the pair statistic relative to
the linear statistic. The pair weights need not be symmetric.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} {I : Finset V} {m : ℕ}

def pairs (q : V → V → ℝ) (I : Finset V) := ∑ i ∈ I, ∑ j ∈ I, q i j

theorem erase_sum (I : Finset V) (b : V → ℝ) :
    (∑ a ∈ I, ∑ i ∈ I.erase a, b i) = (I.card - (1 : ℝ)) * ∑ i ∈ I, b i := by
  have e (a : V) (ha : a ∈ I) : ∑ i ∈ I.erase a, b i = (∑ i ∈ I, b i) - b a :=
    eq_sub_of_add_eq (sum_erase_add _ _ ha)
  rw [sum_congr rfl e,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_mul,one_mul]

theorem erase_pairs {q : V → V → ℝ} (h : ∀ i, q i i = 0) (I : Finset V) :
    (∑ a ∈ I, pairs q (I.erase a)) = (I.card - (2 : ℝ)) * pairs q I := by
  have e (a : V) (ha : a ∈ I) :
      pairs q (I.erase a) =
        (∑ i ∈ I.erase a, ∑ j ∈ I, q i j) - (∑ i ∈ I, q i a) := by
    have v (i : V) (_ : i ∈ I.erase a) :
        (∑ j ∈ I.erase a, q i j) = (∑ j ∈ I, q i j) - q i a :=
      eq_sub_of_add_eq (sum_erase_add _ _ ha)
    have u := sum_erase_add I (fun i => q i a) ha
    rw [h,add_zero] at u
    rw [pairs,sum_congr rfl v,sum_sub_distrib,u]
  rw [sum_congr rfl e,sum_sub_distrib,erase_sum,
    sum_comm (s := I) (t := I) (f := fun a i => q i a),pairs]
  ring

theorem average_pairs (b : V → ℝ) {q : V → V → ℝ}
    (diag : ∀ i, q i i = 0) (hp : 2 ≤ m) (l : m ≤ I.card)
    (local_bound : ∀ J ⊆ I, J.card = m → (∑ i ∈ J, b i) ≤ pairs q J) :
    (I.card - (1 : ℝ)) * (∑ i ∈ I, b i) ≤ (m - (1 : ℝ)) * pairs q I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases e : I.card = m
    · rw [e]
      have t : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      exact mul_le_mul_of_nonneg_left (local_bound I Subset.rfl e) (sub_nonneg.mpr t)
    have lt : (2 : ℝ) < I.card := by exact_mod_cast (show 2 < I.card by omega)
    have w (a : V) (ha : a ∈ I) :
        (I.card - (2 : ℝ)) * (∑ i ∈ I.erase a, b i) ≤
        (m - (1 : ℝ)) * pairs q (I.erase a) := by
      have c := card_erase_of_mem ha
      have t := ih (I.erase a) (erase_ssubset ha) (by omega)
        (fun J j => local_bound J (j.trans (erase_subset _ _)))
      rw [c,Nat.cast_sub (show 1 ≤ I.card by omega),Nat.cast_one] at t
      rw [show (I.card : ℝ) - 2 = I.card - 1 - 1 by ring]
      exact t
    have t := sum_le_sum w
    rw [← mul_sum,← mul_sum,erase_sum,erase_pairs diag] at t
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr lt)).mp
    linarith only [t]

#print axioms erase_pairs
#print axioms average_pairs
end Bounds86
