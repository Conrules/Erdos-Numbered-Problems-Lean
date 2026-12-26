import ErdosGraph3.RadoMean
import ErdosGraph3.RadoCubic
import ErdosGraph3.RadoDigraph
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Problem 112, the mean shortfall bound

For every n >= 1,

    10000 k(n,3) + 3213 <= 7687 n^2 + 11826 n.

This improves the explicit quadratic coefficient from RadoAffine.
As with the earlier bound, the interest is in finite orders. For large
n the known order of growth is n^2 / log n (arXiv:1707.09556).
-/

noncomputable section
namespace Bounds112
open Finset Mean

theorem Limited.mean_bound {V : Type} {G : V → V → Prop} {s : Finset V} {k : ℕ}
    (h : Limited G k s) :
    (deficit G k s : ℝ) + W k * #s ≤ W k * P k := by
  induction k generalizing s with
  | zero =>
    have z : #s = 0 := by have := h.order; omega
    rw [deficit,z]
    norm_num [W,P]
  | succ k ih =>
    by_cases z : #s = 0
    · rw [deficit,z]
      simp only [Nat.cast_zero,mul_zero,zero_tsub,add_zero]
      unfold W P
      positivity
    obtain ⟨a,ha,e,t⟩ := h.mean (by omega) (fun t ht => ih (s := t) ht)
    rw [e,Nat.cast_succ]
    exact Mean.step (by positivity) ha t

theorem Limited.mean_order {V : Type} {G : V → V → Prop} {s : Finset V} {k : ℕ}
    (h : Limited G k s) : (#s : ℝ) ≤ P k := by
  have t : 0 < W k := by unfold W; positivity
  exact le_of_mul_le_mul_left (le_trans (le_add_of_nonneg_left (by positivity)) h.mean_bound) t

theorem upper_mean {n : ℕ} (hn : 1 ≤ n) :
    10000 * dirRamsey3 n + 3213 ≤ 7687*n^2 + 11826*n := by
  obtain _|k := n
  · omega
  have b : Ceiling k ⌊P k⌋₊ :=
    fun _ _ h => Nat.le_floor (Limited.mean_order h)
  have r := (Nat.cast_le (α := ℝ)).mpr b.ramsey
  rw [Nat.cast_add,Nat.cast_one] at r
  have q := Nat.floor_le (show 0 ≤ P k by unfold P; positivity)
  unfold P at q r
  have z : 10000 * (dirRamsey3 (k+1) : ℝ) + 3213 ≤
      7687*((k : ℝ)+1)^2 + 11826*(k+1) := by
    linarith only [r,q]
  exact_mod_cast z

theorem erdos112_mean {n : ℕ} (hn : 1 ≤ n) :
    10000 * directed n 3 + 3213 ≤ 7687*n^2 + 11826*n := by
  rw [directed_three]
  exact upper_mean hn

theorem erdos112_improved {n : ℕ} (hn : 9 ≤ n) : directed n 3 ≤ n^2-n := by
  have t := erdos112_mean (n := n) (by omega)
  have b : 7687*n^2 + 11826*n < 10000*n^2+13213-10000*n := by
    have r : 2313*n^2 + 13213 > 21826*n := by nlinarith
    omega
  omega

#print axioms Limited.mean_bound
#print axioms erdos112_mean
#print axioms erdos112_improved
end Bounds112
