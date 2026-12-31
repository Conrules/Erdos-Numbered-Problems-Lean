import ErdosGraph3.PartiteMoment

/-!
# Accounting for the ordering of each edge

Use t! times the edge count to count ordered edges. This
keeps the factorial in the leading constant in every
uniformity.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


def surplus (n t r m : ℕ) :=
  (t+1).factorial * m - n^t * (r-1)

theorem weight_moment (p : 0 < r)
    (i : ((t+1)*m - n.choose t * (r-1))^r ≤
      (n.choose t)^(r-1) * (n.descFactorial r * b)) :
    (surplus n t r m)^r ≤ (n^t)^(r-1) * (n^r * (t.factorial*b)) := by
  have h := Nat.descFactorial_le_pow n t
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have y : surplus n t r m ≤ t.factorial * ((t+1)*m - n.choose t * (r-1)) := by
    rw [surplus,Nat.factorial_succ,Nat.mul_sub t.factorial,← mul_assoc,← mul_assoc,mul_comm (t+1)]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _
  refine (Nat.pow_le_pow_left y r).trans ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ i).trans ?_
  calc
    _ = (t.factorial * n.choose t)^(r-1) * (n.descFactorial r * (t.factorial*b)) := by
      rw [mul_pow,show t.factorial^r = t.factorial^(r-1)*t.factorial by
        rw [← pow_succ,Nat.sub_add_cancel p]]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left h _)
      (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _))

theorem same_order (p : 0 < r) (n t : ℕ) :
    (surplus n t r (boxNumber n (t+1) r))^r ≤
      (n^t)^(r-1) * (n^r * (t.factorial * boxNumber n t r)) := by
  obtain ⟨A,w,h,j⟩ := achieves n (t+1) p
  have y := general_moment p w (fun D i => le_box common_size
    (fun m => h (extend_box (D := D) i m)))
  rw [j,Fintype.card_fin] at y
  exact weight_moment p y

#print axioms weight_moment
#print axioms same_order
end Bounds1158
