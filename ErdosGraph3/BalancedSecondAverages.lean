import ErdosGraph3.BalancedSecondRaw

/-!
# Averages over a row budget

Divide sums by x^r at every step. Deleted rows leave unused
budget. Consequently a nonnegative constant has average at
most that constant.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

def avg (x : ℝ) (r : ℕ) (R : Finset α) (f : α → ℝ) := (∑ i ∈ R, f i)/x^r

abbrev sizes (P : α → Finset β) (C : Finset β) (x : ℝ) (t : ℕ) (i : α) :=
  width x t #(row P C i)

abbrev moment (P : α → Finset β) (R : Finset α) (C : Finset β)
    (x : ℝ) (r t k : ℕ) := avg x r R (fun i => (sizes P C x t i)^k)

variable {f g : α → ℝ}

lemma avg_mono (p : 0 ≤ x) (r : ℕ) (h : ∀ i ∈ R, f i ≤ g i) :
    avg x r R f ≤ avg x r R g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma avg_const (p : 0 < x) (d : (#R:ℝ) ≤ x^r) (q : 0 ≤ c) :
    avg x r R (fun _ => c) ≤ c := by
  rw [avg,sum_const,nsmul_eq_mul,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left d q

lemma avg_add : avg x r R (fun i => f i+g i) = avg x r R f + avg x r R g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

lemma avg_sub : avg x r R (fun i => f i-g i) = avg x r R f - avg x r R g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

lemma avg_mul : avg x r R (fun i => c*f i) = c*avg x r R f := by
  rw [avg,avg,← Finset.mul_sum,mul_div_assoc]

lemma avg_div : avg x r R (fun i => f i/c) = avg x r R f / c := by
  simp only [avg,div_eq_mul_inv,← Finset.sum_mul]
  ring

lemma first (P : α → Finset β) (R : Finset α) (C : Finset β) (x : ℝ) (r t : ℕ) :
    avg x r R (sizes P C x t) = density x r (t+1) (entries P R C) := by
  simp only [avg,sizes,width,density,entries,Nat.cast_sum,Nat.add_sub_cancel]
  simp only [div_eq_mul_inv,mul_inv_rev,← Finset.sum_mul]
  ring

#print axioms avg_mono
#print axioms avg_const
#print axioms first
end Bounds714.Second
