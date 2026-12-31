import ErdosGraph3.PlaneGreedyHoles

/-!
# Cost on a single missed block

Suppose a one-unit increase in a load multiplies its weight
by at most four. Over a subset of a missed block, all other
blocks can contribute to at most one candidate each.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T Q : Finset P} {a : P}
  {n k m H : ℕ} {α β x y z u v : ℝ} {f g : ℕ → ℝ}

variable [Fintype L]

lemma local_change (h : Family A n) (l : ∀ s, 0 ≤ f s) (o : Monotone f)
    (g : ∀ s, f (s+1) ≤ 4*f s) (e : hits A S i = 0) (a : Q ⊆ A i) :
    ∑ p ∈ Q, (potential A f (insert p S) - potential A f S) ≤
      3*potential A f S + 3*n*f 0 := by
  refine (changes o A Q S).trans ?_
  have t : 3*(n:ℝ)*f 0 = ∑ j : L, if j = i then 3*(n:ℝ)*f 0 else 0 := by simp
  rw [t,potential,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have v : diff f (hits A S j) ≤ 3*f (hits A S j) := by
    unfold diff
    linarith only [g (hits A S j)]
  by_cases b : j = i
  · subst j
    have z : ((A i ∩ Q).card:ℝ) ≤ n :=
      Nat.cast_le.mpr ((card_le_card inter_subset_left).trans_eq (h.uniform i))
    rw [if_pos rfl,e]
    rw [e] at v
    exact (mul_le_mul z v (diff_nn o _) (by positivity)).trans (by linarith [l 0])
  have z : ((A j ∩ Q).card:ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card (inter_subset_inter_left a)).trans (h.linear b)
  rw [if_neg b,add_zero]
  exact (mul_le_of_le_one_left (diff_nn o _) z).trans v

lemma cover_one (e : i ∈ missed A S) (g : a ∈ A i) :
    holes A (insert a S) + 1 ≤ holes A S := by
  have v := single_le_sum (f := fun j => if a ∈ A j then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) e
  rw [if_pos g] at v
  linarith only [v.trans (recovered A a S)]
#print axioms local_change
#print axioms cover_one
end Bounds1159.Greedy
