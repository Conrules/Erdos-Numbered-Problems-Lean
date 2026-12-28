import ErdosGraph3.ClippedChoice

/-!
# A deterministic bound for loss of entropy credit

The score of the updated row is at least the ordinary update of the old
score minus a charge proportional to the expected red exposure at the site.
This is a pointwise inequality for every possible choice of image.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u v : V → ℝ} {P : Law B} {z i j : V}

lemma correction {x h : ℝ} (m : 1 < M) (xp : 0 ≤ x) (hn : 0 ≤ h) (sm : h ≤ 1/2) :
    score M x / (1-h) - 4*x*h/log M ≤ score M (x/(1-h)) := by
  rcases xp.eq_or_lt with eq|p
  · simp [← eq]
  have hp : 0 < 1-h := by linarith
  have lp := log_pos m
  have u : -log (1-h) ≤ 2*h := by
    have b := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at b
    refine b.trans ?_
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp]
    nlinarith
  have c : -log (1-h) ≤ 4*h*(1-h) := by nlinarith
  unfold score
  rw [log_div p.ne' hp.ne']
  field_simp
  linarith only [c]

lemma Choice.score_step (l : Choice P G n D M v) (m : 1 < M) (bw : Bounded B w M)
    (hi : i ∈ B) (z : V) :
    P.row G (fun j => score M (w j)) z i - 4*w i*P.hit G i/log M ≤
      score M (clip P G M w z i) := by
  have p := (bw i hi).1
  have hn := P.hit_nonneg G i
  have lp := log_pos m
  refine le_trans ?_ (score_clip m (P.row G w z i))
  unfold Law.row
  split
  · rw [score_zero,sub_nonpos]
    positivity
  exact correction m p hn (l.safe i hi)

lemma Choice.tax (l : Choice P G n D M v) (b : Board G B n D k)
    (m : 1 < M) (bw : Bounded B w M) (cap : contact G B w v ≤ 2*n*D) :
    ∑ i ∈ B, 4*w i*P.hit G i/log M ≤ rowTax D M := by
  have sum : (∑ i ∈ B, 4*w i*P.hit G i) * n ≤ 8 * contact G B w v := by
    unfold contact
    rw [Finset.sum_mul,Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have f : P.hit G i * n ≤ 2 * mass (near G B i) v := by
      unfold Law.hit mass
      rw [Finset.sum_mul,Finset.mul_sum]
      exact sum_le_sum fun j hj => l.point j (near_subset hj)
    linarith only [mul_le_mul_of_nonneg_left f (bw i hi).1]
  simp_rw [rowTax,div_eq_mul_inv]
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr (log_pos m)).le
  apply le_of_mul_le_mul_right _ b.np
  linarith only [sum,cap]

#print axioms correction
#print axioms Choice.score_step
#print axioms Choice.tax
end Bounds567.Packing.Clipped
