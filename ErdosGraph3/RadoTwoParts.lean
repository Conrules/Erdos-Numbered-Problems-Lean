import ErdosGraph3.RadoPart

/-!
# Two parts with bounded internal degree

For a split with maximum degree D on each side, use a positive
activity t with u = (1+D)t <= 1. The defect compared with the
bipartite argument is absorbed in u. There is no restriction on
the edges between the two parts.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical
variable {V : Type} {G : V → V → Prop} {A B : Finset V} {D u t s y : ℝ}

theorem side_price (a : Sparse G A D) (B : Finset V)
    (hd : 0 ≤ D) (ht : 0 < t) (hs : 0 < s) :
    s * log (Z G A (t/s)) ≤ (1+(1+D)*t) * log (Z G (A ∪ B) t) := by
  have e := log_le_log (Z_pos G A ht) (Z_mono G (subset_union_left (s₂ := B)) ht)
  have w := mul_le_mul_of_nonneg_left (Z_upper G A (div_pos ht hs)) hs.le
  rw [mul_left_comm s (#A : ℝ),mul_div_cancel₀ _ hs.ne'] at w
  exact w.trans ((a.lower hd ht).trans
    (mul_le_mul_of_nonneg_left e (by positivity)))

theorem part_estimate (a : Sparse G A D) (b : Sparse G B D) (d : Disjoint A B)
    (hd : 0 ≤ D) (ht : 0 < t) (hs : 0 < s) (hu : (1+D)*t = u) :
    (s-1-u)*Z G (A ∪ B) t * log (Z G (A ∪ B) t) ≤
      s*log s * mass G (A ∪ B) A t + s*(1+u)*mass G (A ∪ B) B t := by
  have g := mul_le_mul_of_nonneg_left (comparison b d ht hs) hs.le
  have r := mul_le_mul_of_nonneg_left (side_price a B hd ht hs) (Z_pos G (A ∪ B) ht).le
  rw [hu] at g r
  linarith only [g,r]

theorem sparse_ratio (a : Sparse G A D) (b : Sparse G B D) (d : Disjoint A B)
    (hd : 0 ≤ D) (ht : 0 < t) (hu : (1+D)*t = u) (small : u ≤ 1)
    (hs : 3 ≤ s) (ls : 2 + log s ≤ s) :
    2 * (Z G (A ∪ B) t * log (Z G (A ∪ B) t)) ≤
    s*(1+2*u)*Y G (A ∪ B) t := by
  have sp : 0 < s := by linarith
  have lp : 0 < s-1-u := by linarith
  have up : 0 < u := hu ▸ (show 0 < (1+D)*t by positivity)
  have q : 1+u+log s ≤ (s-1-u)*(1+2*u) := by
    have h : 0 ≤ s-2-u := by linarith
    linarith only [ls,mul_nonneg up.le h]
  have i := part_estimate a b d hd ht sp hu
  have j := part_estimate b a d.symm hd ht sp hu
  rw [union_comm B A] at j
  have r : 2*(s-1-u)*Z G (A ∪ B) t * log (Z G (A ∪ B) t) ≤
      s*(1+u+log s)*Y G (A ∪ B) t := by
    rw [← mass_add G d]
    linarith only [i,j]
  apply le_of_mul_le_mul_left _ lp
  have p := mul_nonneg sp.le (Y_nonneg G (A ∪ B) ht.le)
  linarith only [r,mul_le_mul_of_nonneg_left q p]

theorem sparse_test (a : Sparse G A D) (b : Sparse G B D) (d : Disjoint A B)
    (hd : 0 ≤ D) (ht : 0 < t) (hu : (1+D)*t = u) (small : u ≤ 1)
    (hs : 3 ≤ s) (ls : 2 + log s ≤ s) (hy : 0 < y) :
    (1+log y)*(t + Z G (A ∪ B) t) ≤
    (1+log y + y/t)*t + (s*(1+2*u)/2)*Y G (A ∪ B) t := by
  have r := sparse_ratio a b d hd ht hu small hs ls
  have p := tangent (Z_pos G (A ∪ B) ht) hy
  linarith only [r,p,div_mul_cancel₀ y ht.ne']

#print axioms sparse_ratio
#print axioms sparse_test
end Bounds112.HardCore
