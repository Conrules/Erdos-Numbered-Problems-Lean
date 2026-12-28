import ErdosGraph3.CubeAdjoin

/-!
# Common refinement by counting unused Fourier energy

For a family of query spaces L_j with a shared subspace P,
either many have small remaining projection energy, or one
new mask outside P occurs in many L_j. The fraction retained
in either branch only depends on N, even when the query spaces
are large.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V W : Type*} [LinearOrder V] [Fintype V] {N m : ℕ}
  {P L : Finset (Finset V)} {u : Finset V → ℝ}

def tailEnergy (u : Finset V → ℝ) (P L : Finset (Finset V)) :=
  ∑ S ∈ L \ P, coeff u S ^ 2

theorem tail_sq (s : P ⊆ L) (u : Finset V → ℝ) :
    (uniform V).E (fun x => (proj P u x - proj L u x)^2) = tailEnergy u P L := by
  have e (x : Finset V) : proj P u x - proj L u x = -(proj (L \ P) u x) := by
    have y : proj (L \ P) u x + proj P u x = proj L u x :=
      sum_sdiff s
    rw [← y]
    ring
  simp only [e,sq,neg_mul_neg]
  rw [proj_inner]
  exact sum_congr rfl fun S h => by rw [proj_coeff,if_pos h,sq]

theorem energy_total (J : Finset W) (A : W → Finset (Finset V))
    (hu : ∀ x, u x ^ 2 ≤ 1)
    (h : ∀ S ∉ P, (J.filter fun j => S ∈ A j).card ≤ m) :
    (∑ j ∈ J, tailEnergy u P (A j)) ≤ m := by
  have v (j : W) : tailEnergy u P (A j) =
      ∑ S, if S ∈ A j \ P then coeff u S ^ 2 else 0 := by
    have e : (univ.filter fun S => S ∈ A j \ P) = A j \ P := by ext; simp
    rw [← sum_filter,e,tailEnergy]
  simp_rw [v]
  rw [sum_comm]
  have e (S : Finset V) (_ : S ∈ univ) :
      (∑ j ∈ J, if S ∈ A j \ P then coeff u S ^ 2 else 0) ≤
        (m : ℝ) * coeff u S ^ 2 := by
    by_cases z : S ∈ P
    · simp only [mem_sdiff,z,not_true_eq_false,and_false,if_false,sum_const_zero]
      positivity
    · simp only [mem_sdiff,z,not_false_eq_true,and_true]
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h S z) (sq_nonneg _)
  refine (sum_le_sum e).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((bessel _ u).trans ((uniform V).le hu))

theorem energy_step (J : Finset W) (A : W → Finset (Finset V)) (P : Finset (Finset V))
    (hu : ∀ x, u x ^ 2 ≤ 1) (big : (N^4+1)*m < J.card) :
    m < (J.filter fun j => (N : ℝ)^4 * tailEnergy u P (A j) ≤ 1).card ∨
    ∃ S ∉ P, m < (J.filter fun j => S ∈ A j).card := by
  by_contra! t
  have a := energy_total J A hu t.2
  let p := fun j => (N : ℝ)^4 * tailEnergy u P (A j) ≤ 1
  have e (j : W) (_ : j ∈ J) : (1 : ℝ) ≤
      (if p j then (1 : ℝ) else 0) + (N : ℝ)^4 * tailEnergy u P (A j) := by
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => sq_nonneg _))
    · rename_i g
      rw [zero_add]
      exact (lt_of_not_ge g).le
  have z := sum_le_sum e
  rw [sum_add_distrib,← sum_filter,← mul_sum,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,mul_one] at z
  have b : ((J.filter p).card : ℝ) ≤ m := Nat.cast_le.mpr (show (J.filter p).card ≤ m from t.1)
  have c : (((N : ℝ)^4+1)*m) < J.card := by exact_mod_cast big
  linarith only [z,b,c,mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ (N : ℝ)^4 by positivity)]

#print axioms tail_sq
#print axioms energy_total
#print axioms energy_step
end Bounds86
