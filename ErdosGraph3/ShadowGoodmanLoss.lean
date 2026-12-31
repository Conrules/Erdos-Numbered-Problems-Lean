import ErdosGraph3.ShadowGoodmanClip

/-!
# Bounding the total contribution of negative mixed entries

For each y use just one cut. Its rows are the neighbours
of y and its columns are the z where the mixed product
is negative. This bounds the clipping cost by nL.
-/

noncomputable section
namespace Bounds1178.Goodman
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z i : V}
  {L s : ℝ} {A B : Finset V} {g : V → V → ℝ} {k : ℕ}

def surplus (G : SimpleGraph V) : ℝ := ∑ y, ∑ z, sign G y z * diff G y z

lemma row_loss (h : Cut G L) (y : V) :
    ∑ z, sign G y z * max (diff G y z) 0 ≤
    (∑ z, sign G y z * diff G y z) + L := by
  let B := univ.filter fun z => diff G y z < 0
  have t : -L ≤ ∑ z ∈ B, diff G y z := by
    rw [diff_sum]
    exact h _ _
  have p (z : V) : sign G y z * max (diff G y z) 0 ≤
      sign G y z * diff G y z - if diff G y z < 0 then diff G y z else 0 := by
    by_cases a : diff G y z < 0
    · rw [if_pos a,max_eq_right a.le,mul_zero]
      have b := (le_abs_self (sign G y z)).trans (sign_abs G y z).le
      linarith only [mul_le_mul_of_nonpos_right b a.le]
    · rw [if_neg a,max_eq_left (le_of_not_gt a),sub_zero]
  apply (sum_le_sum (s := univ) (fun z _ => p z)).trans
  rw [sum_sub_distrib,← sum_filter]
  unfold B at t
  linarith only [t]

lemma loss (h : Cut G L) : score G (diff G) 0 univ univ ≤ surplus G + size V*L := by
  have a := sum_le_sum (s := univ) fun y _ => row_loss h y
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at a
  simpa only [score,surplus,zero_add,size] using a

#print axioms row_loss
#print axioms loss
end Bounds1178.Goodman
