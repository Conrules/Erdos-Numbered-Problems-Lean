import ErdosGraph3.StarMatrix
import ErdosGraph3.StarRanks

/-!
# A symmetric design with zero diagonal is impossible here

The order is nonzero, the row sum is d and the square is
(d-t)I + tJ. On the orthogonal complement of the constants
the trace obstruction forces d-t to divide t^2. We use this
with d-t strictly larger than t^2.

Compare the endpoint obstruction in Theorem 1 of Omar,
https://github.com/omar7550/math-open-problems/tree/main/multicolor-bipartite-hypergraph-ramsey
Here the matrix will arise by completing a graph on one fewer
vertex in the Ramsey problem.
-/

noncomputable section
namespace Bounds558.Extremal
open Bounds552 Matrix
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {A : Matrix V V ℝ} {d t : ℕ}

theorem trace_obstruction (pos : 0 < t) (big : t^2+t < d)
    (z : A.trace = 0) (sym : ∀ x y, A x y = A y x)
    (reg : ∀ x, ∑ y, A x y = d)
    (sq : A*A = ((d:ℝ)-t) • (1 : Matrix V V ℝ) + (t:ℝ) • J V) : False := by
  let N := (Fintype.card V:ℝ)
  have n : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := V))
  let S := N⁻¹ • J V
  have left : J V * A = (d:ℝ) • J V := by
    ext x y
    simp only [Matrix.mul_apply,J_apply,one_mul,Matrix.smul_apply,smul_eq_mul,mul_one]
    rw [← reg y]
    exact Finset.sum_congr rfl fun a _ => sym a y
  have right : A * J V = (d:ℝ) • J V := by
    ext x y
    simp [Matrix.mul_apply,reg]
  have js : J V*S = J V := by
    unfold S
    rw [Matrix.mul_smul,ones_sq,← show N = (Fintype.card V:ℝ) from rfl,inv_smul_smul₀ n.ne']
  have ss : S*S = S := by rw [show S = N⁻¹ • J V from rfl,Matrix.smul_mul]; exact congrArg _ js
  have sc : Commute S A := (show Commute (J V) A from left.trans right.symm).smul_left _
  have tr : (A*S).trace = (d:ℝ) := by
    unfold S
    rw [Matrix.mul_smul,right,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,trace_J,
      ← show N = (Fintype.card V:ℝ) from rfl]
    field_simp
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have e : (1-S)*(1-S) = 1-S := by
    rw [mul_sub,mul_one,sub_mul,ss,one_mul,sub_self,sub_zero]
  have p : A*A*(1-S) = ((m:ℝ)-r) • (1-S) := by
    rw [sq,add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,mul_sub (J V),mul_one,js,sub_self,
      smul_zero,add_zero,Nat.cast_succ,Nat.cast_succ,add_sub_add_right_eq_sub]
  have a := Two.rank_divisibility (by omega : r < m) e ((Commute.one_left _).sub_left sc)
    p (by rw [mul_sub,mul_one,trace_sub,z,tr,Nat.cast_succ,zero_sub])
  have c : ((r:ℤ)+1)^2 < (m:ℤ)-r := by
    have v : ((r:ℤ)+1)^2 + (r+1) < m+1 := by exact_mod_cast big
    omega
  exact c.not_ge (Int.le_of_dvd (by positivity) a)

#print axioms trace_obstruction
end Bounds558.Extremal
