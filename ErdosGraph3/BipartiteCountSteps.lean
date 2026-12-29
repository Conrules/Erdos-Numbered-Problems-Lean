import ErdosGraph3.BipartiteCountTable
import ErdosGraph3.BipartiteCountJump

/-!
# Three consecutive jumps of unbounded ratio

For k in {8,9,10} and k<l≤2(k−2) the exponent is 4/3 up
to floor(3k/2)−3 and 3/2 thereafter. At the transition, both
thresholds grow by a factor tending to infinity.
-/

noncomputable section
namespace Bounds766.Count
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown Bounds766.Growth
open scoped Classical

open Filter
variable {k l : ℕ}

theorem erdos_766_sparse_to_ten (a : 8 ≤ k) (b : k ≤ 10)
    (lo : k < l) (hi : l ≤ 2*(k-2)) :
    Both k l (if 2*l+6 ≤ 3*k then 4/3 else 3/2) := by
  split
  next h =>
    apply Wenger.erdos_766_four_interval a _ h
    have r : Wenger.first k ≤ k+1 := by interval_cases k <;> decide
    omega
  next h =>
    apply erdos_766_two_table a (by omega) _ hi
    have r : 2*twoStart k ≤ 3*k-4 := by interval_cases k <;> decide
    omega

theorem erdos_766_sparse_jump (a : 8 ≤ k) (b : k ≤ 10)
    (step : l = 3*k/2-3) : Jump k l (l+1) := by
  have u := erdos_766_sparse_to_ten a b (show k < l by omega) (by omega)
  have v := erdos_766_sparse_to_ten a b (show k < l+1 by omega) (by omega)
  rw [if_pos (by omega)] at u
  rw [if_neg (by omega)] at v
  have z : l+1 ≤ k.choose 2 := by subst l; interval_cases k <;> decide
  exact jump_of_orders (by norm_num) (by omega) z u v

theorem three_steps : Jump 8 9 10 ∧ Jump 9 10 11 ∧ Jump 10 12 13 :=
  ⟨erdos_766_sparse_jump (by decide) (by decide) (by decide),
    erdos_766_sparse_jump (by decide) (by decide) (by decide),
    erdos_766_sparse_jump (by decide) (by decide) (by decide)⟩

theorem strict_steps : ∀ᶠ n : ℕ in atTop,
    minExtremalNumber n 8 9 < minExtremalNumber n 8 10 ∧
    minExtremalNumber n 9 10 < minExtremalNumber n 9 11 ∧
    minExtremalNumber n 10 12 < minExtremalNumber n 10 13 := by
  obtain ⟨h,g,w⟩ := three_steps
  filter_upwards [h 1,g 1,w 1] with n a b c
  simpa using And.intro a.2 (And.intro b.2 c.2)

#print axioms erdos_766_sparse_to_ten
#print axioms erdos_766_sparse_jump
#print axioms three_steps
#print axioms strict_steps
end Bounds766.Count
