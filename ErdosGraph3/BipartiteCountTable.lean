import ErdosGraph3.BipartiteCountGrowth

/-!
# Integer certificates for twenty-one or fewer vertices

The entries are sufficient starting values. No optimality of the
entries is assumed. In each row test every possible size of the
smaller part, then allow all larger edge counts up to the size
of the corresponding complete bipartite pattern.
-/

noncomputable section
namespace Bounds766.Count
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown Bounds766.Growth
open scoped Classical

variable {k l : ℕ}

def twoStart : ℕ → ℕ
  | 8 => 10
  | 9 => 11
  | 10 => 13
  | 11 => 15
  | 12 => 17
  | 13 => 19
  | 14 => 22
  | 15 => 23
  | 16 => 26
  | 17 => 28
  | 18 => 31
  | 19 => 33
  | 20 => 36
  | 21 => 38
  | _ => 0

def threeStart : ℕ → ℕ
  | 8 => 14
  | 9 => 17
  | 10 => 21
  | 11 => 23
  | 12 => 27
  | _ => 0

set_option maxHeartbeats 800000 in
theorem two_check (a : 8 ≤ k) (b : k ≤ 21) : Check 1 1 k (twoStart k) := by
  interval_cases k <;> decide

set_option maxHeartbeats 800000 in
theorem three_check (a : 8 ≤ k) (b : k ≤ 12) : Check 2 2 k (threeStart k) := by
  interval_cases k <;> decide

theorem erdos_766_two_table (a : 8 ≤ k) (b : k ≤ 21) (p : twoStart k ≤ l)
    (q : l ≤ 2*(k-2)) : Both k l (3/2) :=
  erdos_766_pair_of_check (two_check a b) (by omega) p q

theorem erdos_766_three_table (a : 8 ≤ k) (b : k ≤ 12) (p : threeStart k ≤ l)
    (q : l ≤ 3*(k-3)) : Both k l (5/3) :=
  erdos_766_triple_of_check (three_check a b) (by omega) p q

#print axioms two_check
#print axioms three_check
#print axioms erdos_766_two_table
#print axioms erdos_766_three_table
end Bounds766.Count
