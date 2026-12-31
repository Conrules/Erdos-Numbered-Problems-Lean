import ErdosGraph3.PlaneGreedyFinish

/-!
# Averaging over available insertions

Assign mass α to the insertion of each available point
and the remaining mass to doing nothing. Combine the
cost estimate with the count of newly covered blocks.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T Q : Finset P} {a : P}
  {n k m H : ℕ} {α β x y z u v : ℝ} {f g : ℕ → ℝ}

variable [Fintype L]

variable [Fintype P]

lemma move_le (s : valid A H S) (α : ℝ) (u : 0 ≤ α) (v : α*Fintype.card P ≤ 1)
    (price : Finset P → ℝ) :
    ∃ T : Finset P, valid A H T ∧ price T ≤
      price S + α * ∑ a ∈ openSet A H S, (price (insert a S) - price S) := by
  let B := univ.filter (fun T : Finset P => valid A H T)
  have b : S ∈ B := mem_filter.mpr ⟨mem_univ _,s⟩
  obtain ⟨T,e,l⟩ := exists_min_image B price ⟨_,b⟩
  refine ⟨T,(mem_filter.mp e).2,?_⟩
  have g : ∑ _ ∈ openSet A H S, (price T - price S) ≤
      ∑ a ∈ openSet A H S, (price (insert a S) - price S) := by
    apply sum_le_sum
    intro a i
    exact sub_le_sub_right (l _ (mem_filter.mpr ⟨mem_univ _,below s i⟩)) _
  rw [sum_const,nsmul_eq_mul] at g
  have c := mul_le_mul_of_nonneg_left g u
  rw [← mul_assoc] at c
  have y : α*(openSet A H S).card ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) u).trans v
  have x := mul_le_mul_of_nonpos_right y (sub_nonpos.mpr (l S b))
  linarith only [c,x]

def score (A : L → Finset P) (f : ℕ → ℝ) (u : ℝ) (S : Finset P) :=
  16*potential A f S + u*holes A S

lemma change (h : Family A n) (p : 0 < H) (o : Monotone f) (q : 0 ≤ u) (S : Finset P) :
    ∑ a ∈ openSet A H S, (score A f u (insert a S) - score A f u S) ≤
      16*(n*potential A (diff f) S) - u*(((n:ℝ)-(saturated A H S).card)*holes A S) := by
  refine le_trans ?_ (sub_le_sub
    (mul_le_mul_of_nonneg_left (global_change h o (openSet A H S) S) (by norm_num))
    (mul_le_mul_of_nonneg_left (recovered_sum h p S) q))
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  exact sum_le_sum fun a _ => by unfold score; exact le_of_eq (by ring)
#print axioms move_le
#print axioms change
end Bounds1159.Greedy
