import ErdosGraph3.BicliqueLocalCount

/-!
# Many four-cycles sharing one edge

Each Ramsey host has an edge on many different four-cycles.
Keep the descending factorial in a finite version of the bound.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

variable [Fintype V]

def target (n : ℕ) : ℝ := (2:ℝ)^(n^2-1) * ((n-1)!:ℝ)^2

theorem through_edge (h : arrows G n n) (p : 2 ≤ n) :
    ∃ x y, G.Adj x y ∧ target n <
      exp 1 * (n:ℝ)^2 * ((#(corners G x y)).descFactorial (n-1):ℝ) := by
  obtain ⟨x,y,j,c⟩ := crowded h p
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  refine ⟨x,y,j,?_⟩
  unfold target
  rw [Nat.succ_sub_one]
  have g : 0 < (k !:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have l := mul_lt_mul_of_pos_right c (sq_pos_of_pos g)
  rw [mul_assoc (exp 1 * ((k.succ:ℝ)^2))] at l
  refine l.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact_mod_cast factorial_cost G x y k

theorem four_cycles (h : arrows G n n) (p : 2 ≤ n) :
    ∃ x y, G.Adj x y ∧ target n <
      exp 1 * (n:ℝ)^2 * (#(corners G x y):ℝ)^(n-1) := by
  obtain ⟨x,y,j,l⟩ := through_edge h p
  refine ⟨x,y,j,l.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact_mod_cast Nat.descFactorial_le_pow _ _
#print axioms through_edge
#print axioms four_cycles
end Bounds560.Local
