import ErdosGraph3.RadoFreeSide
import ErdosGraph3.RadoEntropy

/-!
# A bound using the two independent sides of a bipartite graph

Compare the marginal weights of the occupied subset on A with
independent activity t/s on A. Conditional on that subset, B is a
free side and its entropy cost is at most (1+t) times its occupancy.
Run the comparison again with the sides exchanged. The lower bound
on the partition function given by taking arbitrary subsets of either
side then gives

  2(s-1-t) Z log Z <= s (1+t+log s) Y.

This uses the bipartition itself, in addition to the numerical lower
bound on the independence number.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical
variable {V : Type} {G : V → V → Prop} {A B : Finset V} {s t : ℝ}

theorem marginal_term (G : V → V → Prop) (B I : Finset V) (ht : 0 < t) (hs : 0 < s) :
    wt G t B I * (log (wt G t B I) - log ((t/s)^#I)) ≤
    log s * (wt G t B I * #I) + t * (wt G t B I * #(allowed G I B)) := by
  have z : 0 ≤ wt G t B I := by unfold wt; positivity
  have e : log (wt G t B I) = #I * log t + #(allowed G I B) * log (1+t) := by
    rw [wt,log_mul (by positivity) (by positivity),log_pow,log_pow]
  rw [e,log_pow,log_div ht.ne' hs.ne']
  have b : log (1+t) ≤ t := by
    simpa only [add_sub_cancel_left] using log_le_sub_one_of_pos (show 0 < 1+t by positivity)
  have p := mul_le_mul_of_nonneg_left b
    (mul_nonneg z (Nat.cast_nonneg (α := ℝ) #(allowed G I B)))
  linarith only [p]

theorem marginal (a : Independent G A) (b : Independent G B) (d : Disjoint A B)
    (ht : 0 < t) (hs : 0 < s) :
    Z G (A ∪ B) t * log (Z G (A ∪ B) t) ≤
    Z G (A ∪ B) t * (#A * log (1+t/s)) + log s * mass G (A ∪ B) A t +
      (1+t)*mass G (A ∪ B) B t := by
  have c := compare_sum A.powerset (wt G t B) (fun I => (t/s)^#I)
    (fun _ _ => by unfold wt; positivity) (fun _ _ => by positivity)
    (Z_pos G (A ∪ B) ht) (show 0 < (1+t/s)^#A by positivity)
    (split_Z a b d t).symm (binomial (t/s) A)
  rw [log_pow] at c
  have r := sum_le_sum (s := A.powerset) fun I _ => marginal_term G B I ht hs
  rw [sum_add_distrib,← mul_sum,← mul_sum,← split_A a b d,← split_B a b d] at r
  linarith only [r,c]

theorem free_cost (a : Independent G A) (B : Finset V) (ht : 0 < t) (hs : 0 < s) :
    s * (#A * log (1+t/s)) ≤ (1+t) * log (Z G (A ∪ B) t) := by
  have e := log_le_log (by positivity) (Z_side a (subset_union_left (s₂ := B)) ht.le)
  rw [log_pow] at e
  have h : log (1+t/s) ≤ t/s := by
    simpa only [add_sub_cancel_left] using log_le_sub_one_of_pos (show 0 < 1+t/s by positivity)
  have q := mul_le_mul_of_nonneg_left h hs.le
  rw [mul_div_cancel₀ _ hs.ne'] at q
  have b := mul_le_mul_of_nonneg_left (q.trans (log_one_add_lower ht.le))
    (Nat.cast_nonneg (α := ℝ) #A)
  linarith only [b,mul_le_mul_of_nonneg_left e (show 0 ≤ 1+t by positivity)]

theorem one_side (a : Independent G A) (b : Independent G B) (d : Disjoint A B)
    (ht : 0 < t) (hs : 0 < s) :
    (s-1-t)*Z G (A ∪ B) t * log (Z G (A ∪ B) t) ≤
      s*log s * mass G (A ∪ B) A t + s*(1+t)*mass G (A ∪ B) B t := by
  have g := mul_le_mul_of_nonneg_left (marginal a b d ht hs) hs.le
  have r := mul_le_mul_of_nonneg_left (free_cost a B ht hs) (Z_pos G (A ∪ B) ht).le
  linarith only [g,r]

theorem bipartite (a : Independent G A) (b : Independent G B) (d : Disjoint A B)
    (ht : 0 < t) (hs : 0 < s) :
    2*(s-1-t)*Z G (A ∪ B) t * log (Z G (A ∪ B) t) ≤
      s*(1+t+log s)*Y G (A ∪ B) t := by
  have i := one_side a b d ht hs
  have j := one_side b a d.symm ht hs
  rw [union_comm B A] at j
  rw [← mass_add G d]
  linarith only [i,j]

#print axioms bipartite
end Bounds112.HardCore
