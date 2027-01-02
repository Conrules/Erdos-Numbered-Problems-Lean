import ErdosGraph3.SplitMomentDifferences

/-!
# An explicit threshold for the signed deviation

If all proper subproducts are close to one, a large error
of the full product forces a large signed moment. For two or
more factors the same hypothesis bounds the private means.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {H : Type} [Fintype H] {m r q : ℕ}

variable {b : H → ℝ} {v : Fin q → H → ℝ} {a d K : ℝ}

def Good (b : H → ℝ) (v : Fin q → H → ℝ) (a : ℝ) :=
  ∀ D, D ≠ univ → |submass b v D-1| ≤ a

theorem Good.spare (g : Good b v a) (h : 2 ≤ q) (i : Fin q) :
    1-a ≤ Cubic.spare b (v i) := by
  have t : ({i} : Finset (Fin q)) ≠ univ := by
    intro e
    have f := congrArg Finset.card e
    simp at f
    omega
  have u : (∅ : Finset (Fin q)) ≠ univ := by
    intro e
    have f := congrArg Finset.card e
    simp at f
    omega
  rw [spare_eq b v i]
  linarith only [(abs_le.mp (g _ t)).1,(abs_le.mp (g _ u)).1]

theorem Good.error (g : Good b v a) (h : 0 < q) (p : 0 ≤ a) :
    |submass b v univ-1| ≤ 2^q * |joint b v| + (2:ℝ)^q*a := by
  let U := (univ : Finset (Finset (Fin q))).erase univ
  let f (d : Finset (Fin q)) := (submass b v d - 1) * parity d
  have t : |∑ d ∈ U, f d| ≤ (2:ℝ)^q*a := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _d ∈ U, a := by
        refine sum_le_sum fun d j => ?_
        simpa only [f,parity,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
          using g d (mem_erase.mp j).1
      _ ≤ ∑ _d : Finset (Fin q), a :=
        sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => p)
      _ = _ := by simp [nsmul_eq_mul]
  have e : 2^q * joint b v = (∑ d ∈ U, f d) + f univ :=
    (errors b v h).trans (sum_erase_add _ f (mem_univ univ)).symm
  have z : submass b v univ-1 = 2^q * joint b v - ∑ d ∈ U, f d := by
    rw [e,add_sub_cancel_left]
    simp [f,parity]
  rw [z]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^q)]
  exact add_le_add le_rfl t

#print axioms Good.spare
#print axioms Good.error
end Bounds562.Cubic
