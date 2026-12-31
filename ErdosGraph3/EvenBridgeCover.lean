import ErdosGraph3.EvenBridgeMiddle

/-!
# Covering an interval of ratio 64

Three further halvings suffice above the middle interval.
The resulting colour cost is at most 1.654 n^(2/3) for
B/2 ≤ n < 32B, exactly the range needed for consecutive
base sizes B = 2^(6j+3).
-/

noncomputable section
namespace Bounds555.Bridge
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {a b k m n p q r s B N : ℕ} {x y z : ℝ}

open Filter Real
open scoped Topology

lemma Ready.grow (h : Ready N) (v : 2*N ≤ n)
    (e : Fits (n/2) (x*mass (n/2))) (g : 0 ≤ x)
    (w : (slack+x)*(629961/1000000) ≤ y) : Fits n (y*mass n) := by
  apply (h.half v e).weaken
  rw [← add_mul]
  have t : 0 ≤ slack := by norm_num [slack]
  refine (mul_le_mul_of_nonneg_left (mass_half n) (add_nonneg t g)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right w (mass_nn n)

theorem Ready.cover (h : Ready N) (v : 3*N ≤ B) (b : BaseCase B)
    (j : B ≤ 2*n) (u : n < 32*B) : Fits n (1654/1000*mass n) := by
  have f (a : ℕ) (l : 4*B ≤ a) (r : a < 8*B) : Fits a (158/100*mass a) :=
    h.grow (by omega) (h.middle v b (by omega) (by omega)) (by norm_num) (by norm_num [slack])
  have g (a : ℕ) (l : 8*B ≤ a) (r : a < 16*B) : Fits a (16254/10000*mass a) :=
    h.grow (by omega) (f _ (by omega) (by omega)) (by norm_num) (by norm_num [slack])
  by_cases r : n < 2*B
  · exact h.small v b j r
  by_cases s : n < 4*B
  · exact (h.middle v b (by omega) s).weaken
      (mul_le_mul_of_nonneg_right (by norm_num) (mass_nn n))
  by_cases t : n < 8*B
  · exact (f n (by omega) t).weaken (mul_le_mul_of_nonneg_right (by norm_num) (mass_nn n))
  by_cases a : n < 16*B
  · exact (g n (by omega) a).weaken (mul_le_mul_of_nonneg_right (by norm_num) (mass_nn n))
  exact h.grow (by omega) (g _ (by omega) (by omega)) (by norm_num) (by norm_num [slack])
#print axioms Ready.grow
#print axioms Ready.cover
end Bounds555.Bridge
