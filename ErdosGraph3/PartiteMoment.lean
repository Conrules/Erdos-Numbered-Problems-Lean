import ErdosGraph3.PartiteDiscrete
import Mathlib.Algebra.Order.Chebyshev

/-!
# A power recurrence in the uniformity

Retain the falling factorial and the order n−r. The general
moment estimate also applies to other forbidden families if
all r-fold common links have at most m edges.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


variable [Fintype V]

lemma moments (p : 0 < r) (l : ∀ D : Finset V, #D = r → #(common H t D) ≤ m) :
    ∑ e ∈ level V t, (#(stars H e) - (r-1))^r ≤ (Fintype.card V).descFactorial r * m := by
  have c : ∑ e ∈ level V t, (#(stars H e)).choose r ≤ (Fintype.card V).choose r * m := by
    rw [binomial_moment]
    refine (sum_le_sum (g := fun _ => m) (fun _ i => l _ (mem_powersetCard.mp i).2)).trans ?_
    simp
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left _ c)
  rw [Finset.mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← Nat.descFactorial_eq_factorial_mul_choose,show #(stars H e) - (r-1) =
    #(stars H e) + 1 - r by omega]
  exact Nat.pow_sub_le_descFactorial _ _

theorem general_moment (p : 0 < r) (w : Uniform H (t+1))
    (l : ∀ D : Finset V, #D = r → #(common H t D) ≤ m) :
    ((t+1)*#H - (Fintype.card V).choose t * (r-1))^r ≤
      ((Fintype.card V).choose t)^(r-1) * ((Fintype.card V).descFactorial r * m) := by
  let f := fun e => #(stars H e) - (r-1)
  have i := pow_sum_le_card_mul_sum_pow (f := f) (s := level V t)
    (fun e _ => Nat.zero_le (f e)) (r-1)
  rw [Nat.sub_add_cancel p] at i
  simp only [level,card_powersetCard,card_univ,Nat.cast_id] at i
  have b : (t+1)*#H ≤ ∑ e ∈ level V t, (f e + (r-1)) := by
    rw [← first_moment w]
    exact sum_le_sum fun e _ => by unfold f; omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,level,card_powersetCard,card_univ] at b
  exact (Nat.pow_le_pow_left (Nat.sub_le_iff_le_add.mpr b) _).trans
    (i.trans (Nat.mul_le_mul_left _ (moments p l)))

theorem recurrence (p : 0 < r) (n t : ℕ) :
    ((t+1)*boxNumber n (t+1) r - n.choose t * (r-1))^r ≤
      (n.choose t)^(r-1) * (n.descFactorial r * boxNumber (n-r) t r) := by
  obtain ⟨A,w,h,j⟩ := achieves n (t+1) p
  have b := general_moment p w (fun _ i => smaller h i)
  rwa [j,Fintype.card_fin] at b

#print axioms moments
#print axioms general_moment
#print axioms recurrence
end Bounds1158
