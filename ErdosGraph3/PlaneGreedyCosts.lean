import ErdosGraph3.PlaneGreedyOpen

/-!
# Total cost of an insertion

Assign a nonnegative, increasing function of its load to
each block. We bound the sum of the changes over any list
of candidate points by counting block incidences.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T Q : Finset P} {a : P}
  {n k m H : ℕ} {α β x y z u v : ℝ} {f g : ℕ → ℝ}

variable [Fintype L]

def potential (A : L → Finset P) (f : ℕ → ℝ) (S : Finset P) :=
  ∑ i, f (hits A S i)

def holes (A : L → Finset P) (S : Finset P) : ℝ := (missed A S).card

lemma potential_nn (h : ∀ s, 0 ≤ f s) (A : L → Finset P) (S : Finset P) :
    0 ≤ potential A f S := sum_nonneg fun _ _ => h _

lemma holes_nn (A : L → Finset P) (S : Finset P) : 0 ≤ holes A S := by
  unfold holes
  positivity

lemma count_sat (l : ∀ s, 0 ≤ f s) (g : ∀ s, H ≤ s → x ≤ f s) (A : L → Finset P)
    (S : Finset P) : ((saturated A H S).card:ℝ)*x ≤ potential A f S := by
  have y := sum_le_sum (s := saturated A H S) (fun i e => g (hits A S i) (mem_sat.mp e))
  rw [sum_const,nsmul_eq_mul] at y
  exact y.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => l _))

lemma hole_formula (A : L → Finset P) (S : Finset P) :
    holes A S = ∑ i, if hits A S i = 0 then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

def diff (f : ℕ → ℝ) (s : ℕ) := f (s+1) - f s

lemma diff_nn (h : Monotone f) (s : ℕ) : 0 ≤ diff f s :=
  sub_nonneg.mpr (h (Nat.le_succ _))

omit [Fintype L] in
lemma per_point (h : Monotone f) (S : Finset P) (i : L) (a : P) :
    f (hits A (insert a S) i) - f (hits A S i) ≤ if a ∈ A i then
      diff f (hits A S i) else 0 := by
  have g := h (up A i a S)
  split
  next v => rw [if_pos v] at g; exact sub_le_sub_right g _
  next v => rw [if_neg v,add_zero] at g; exact sub_nonpos.mpr g

lemma changes (h : Monotone f) (A : L → Finset P) (Q S : Finset P) :
    ∑ a ∈ Q, (potential A f (insert a S) - potential A f S) ≤
    ∑ i, ((A i ∩ Q).card:ℝ) * diff f (hits A S i) := by
  simp only [potential,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  refine (sum_le_sum fun a _ => per_point h S i a).trans_eq ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have b : Q.filter (fun a => a ∈ A i) = A i ∩ Q := by ext; simp [and_comm]
  rw [b]

lemma global_change (h : Family A n) (e : Monotone f) (Q S : Finset P) :
    ∑ a ∈ Q, (potential A f (insert a S) - potential A f S) ≤
    (n:ℝ) * potential A (diff f) S := by
  refine (changes e A Q S).trans ?_
  rw [potential,mul_sum]
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card inter_subset_left).trans_eq (h.uniform i))) (diff_nn e _)
#print axioms count_sat
#print axioms hole_formula
#print axioms changes
#print axioms global_change
end Bounds1159.Greedy
