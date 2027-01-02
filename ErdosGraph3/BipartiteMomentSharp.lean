import ErdosGraph3.BipartiteMomentComparison

/-!
# Explicit bounds for multicolour complete bipartite Ramsey numbers

For k ≥ 2 and s ≥ 3 this gives the forcing order
t k^s + (k−1) choose(s,2) + s for K_{s,t+1}.
No restriction comparing the two parts is required.
-/

noncomputable section
namespace Bounds558.Moment
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {n k r t s a b m j p q d : ℕ}
  {f : Fin k → ℕ}

theorem strict (a : 2 ≤ k) (j : 1 ≤ s) (h : loss k (s+1) ≤ m) :
    (m-loss k (s+1))*m.descFactorial (s+1) < spaced m k (s+1+1) := by
  have l : 1 ≤ k := by omega
  have w : 0 < extra k s := by
    have b := Nat.choose_pos (by omega : 2 ≤ s+1)
    have i : 0 < k-1 := by omega
    unfold extra fee
    positivity
  rw [spaced,Nat.descFactorial_succ]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ (comparison l m s))
  rw [← mul_assoc,← mul_assoc,account l h]
  have z : 0 < m.descFactorial s := Nat.descFactorial_pos.mpr (by unfold loss at h;omega)
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right w) z

theorem first (a : 1 ≤ k) (s t : ℕ) :
    Forces k (s+1) (t+1) (t*k^(s+1)+loss k s+2) := by
  apply force a
  refine lt_of_lt_of_le ?_ (comparison a _ _)
  apply Nat.mul_lt_mul_of_pos_right (by omega)
  apply Nat.descFactorial_pos.mpr
  unfold loss
  omega

theorem sharper (a : 2 ≤ k) (b : 3 ≤ s) (t : ℕ) :
    Forces k s (t+1) (t*k^s+(k-1)*s.choose 2+s) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s by omega)
  rw [add_comm 2 d] at b ⊢
  change Forces k (d+1+1) (t+1) (t*k^(d+1+1)+(k-1)*(d+1+1).choose 2+(d+1+1))
  rw [← add_assoc,add_assoc (t*_) _ (d+1)]
  apply force (by omega)
  have z := strict (m := t*k^(d+1+1)+loss k (d+1)) a (by omega : 1 ≤ d) (Nat.le_add_left _ _)
  rw [Nat.add_sub_cancel] at z
  exact z

#print axioms strict
#print axioms first
#print axioms sharper
end Bounds558.Moment
