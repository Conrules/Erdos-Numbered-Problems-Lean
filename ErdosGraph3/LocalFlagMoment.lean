import ErdosGraph3.LocalFlagBoard

/-!
# Moments of incidences with a set

Only the uniform degree and the pairwise intersection bound
are used in the variance estimate. The diagonal term is
bounded separately.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

namespace Board
variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

variable (B : Board X q N)

def hit (T : Finset X) (x : X) := #(nbr B.I T x)

def bit (x y : X) := if B.I x y then 1 else (0:ℕ)

lemma row (T : Finset X) (x : X) : B.hit T x = ∑ y ∈ T, B.bit x y := by
  simp only [hit,nbr,bit,← sum_filter,sum_const,smul_eq_mul,mul_one]

lemma column (T : Finset X) (y : X) : ∑ x ∈ T, B.bit x y = B.hit T y := by
  rw [B.row]
  exact sum_congr rfl fun x _ => by simp only [bit,B.symm x y]

lemma first (T : Finset X) : q * ∑ x, B.hit T x = #T * N := by
  simp only [row]
  rw [sum_comm,mul_sum]
  simp only [column,hit,B.degree,sum_const,smul_eq_mul]

lemma split (T : Finset X) :
    ∑ x, B.hit T x ^ 2 = ∑ y ∈ T, ∑ z ∈ T, ∑ x, B.bit x y * B.bit x z := by
  simp only [sq,row,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

lemma together (y z : X) :
    ∑ x, B.bit x y * B.bit x z = #(nbr B.I univ y ∩ nbr B.I univ z) := by
  have e : univ.filter (fun x => B.I y x ∧ B.I z x) = nbr B.I univ y ∩ nbr B.I univ z := by
    ext;simp
  have r (x : X) : B.bit x y * B.bit x z = if B.I y x ∧ B.I z x then 1 else 0 := by
    simp only [bit,B.symm x y,B.symm x z]
    split_ifs <;> simp_all
  simp only [r,← sum_filter,e,sum_const,smul_eq_mul,mul_one]

lemma codegree (y z : X) :
    q^2 * ∑ x, B.bit x y * B.bit x z ≤ N + if z = y then q*N else 0 := by
  rw [together]
  by_cases e : z = y
  · rw [if_pos e,e,inter_self,sq,mul_assoc,B.degree]
    omega
  rw [if_neg e,add_zero]
  exact B.common _ _ (Ne.symm e)

theorem second (T : Finset X) :
    q^2 * ∑ x, B.hit T x ^ 2 ≤ N * #T^2 + q*N*#T := by
  rw [split,mul_sum]
  refine le_trans (sum_le_sum (fun y _ => show q^2 * _ ≤
    ∑ z ∈ T, (N + if z = y then q*N else 0) from by
      rw [mul_sum]; exact sum_le_sum fun z _ => B.codegree y z)) ?_
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',sum_ite_mem,inter_self]
  exact le_of_eq (by ring)

end Board

#print axioms Board.first
#print axioms Board.together
#print axioms Board.codegree
#print axioms Board.second
end Bounds667.Flags
