import ErdosGraph3.CubeDenseDegrees

/-!
# Exact minimum square counts at high edge densities

For n ≥ 3 and m = 0,...,n the minimum at density at least
1 - m/(4n) is attained at equality. Its exact value is
2^n times bound n (m/4) (m/4) divided by eight, with the
first division in the natural numbers. At density 3/4 it is
3·2^n·a·(n-2a-2)/16 for a = floor(n/4).

There is no rule assumption on competing graphs. This is a
high-density supersaturation result for the setting of
https://www.erdosproblems.com/86, away from the conjectured
square-free threshold.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Bounds86.Dense

theorem erdos_86_dense_grid {n m : ℕ} (hn : 3 ≤ n) (hm : m ≤ n) :
    ∃ K : Graph n, K ≤ cube n ∧
      8 * K.edgeSet.ncard = 2^n * (4*n-m) ∧
      8 * (squareCount K : ℝ) = (2:ℝ)^n * bound n (m/4) ((m:ℝ)/4) ∧
      ∀ H : Graph n, H ≤ cube n → 2^n * (4*n-m) ≤ 8 * H.edgeSet.ncard →
        squareCount K ≤ squareCount H := by
  refine ⟨graph n m,graph_sub _ _,?_,graph_squares hn hm,?_⟩
  · have t : 8 * ((graph n m).edgeSet.ncard : ℝ) = (2:ℝ)^n * ((4*n-m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ 4*n),Nat.cast_mul,Nat.cast_ofNat]
      linarith only [graph_edges hn hm]
    exact_mod_cast t
  intro H h e
  have v : (2:ℝ)^n * ((4*n-m : ℕ) : ℝ) ≤ 8 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast e
  rw [Nat.cast_sub (by omega : m ≤ 4*n),Nat.cast_mul,Nat.cast_ofNat] at v
  have u : (2:ℝ)^n * (n-(m:ℝ)/4) ≤ 2 * (H.edgeSet.ncard : ℝ) := by linarith only [v]
  have w := Dense.lower h (slope_pos (by omega) (show 4*(m/4) ≤ n by omega)).le u
  rw [← graph_squares hn hm] at w
  exact_mod_cast (show (squareCount (graph n m) : ℝ) ≤ squareCount H by linarith only [w])

theorem erdos_86_three_quarters {n : ℕ} (hn : 3 ≤ n) :
    ∃ K : Graph n, K ≤ cube n ∧
      8 * K.edgeSet.ncard = 2^n * (3*n) ∧
      16 * squareCount K = 3*2^n*(n/4)*(n-2*(n/4)-2) ∧
      ∀ H : Graph n, H ≤ cube n → 2^n * (3*n) ≤ 8 * H.edgeSet.ncard →
        squareCount K ≤ squareCount H := by
  obtain ⟨K,h,e,v,q⟩ := erdos_86_dense_grid hn (le_refl n)
  rw [show 4*n-n = 3*n by omega] at e q
  refine ⟨K,h,e,?_,q⟩
  have w : 16 * (squareCount K : ℝ) =
      3*(2:ℝ)^n*((n/4:ℕ):ℝ)*((n-2*(n/4)-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n - 2*(n/4)),
      Nat.cast_sub (by omega : 2*(n/4) ≤ n),Nat.cast_mul,Nat.cast_ofNat]
    unfold bound slope at v
    linarith only [v]
  exact_mod_cast w

theorem erdos_86_dense_equality {n m : ℕ} {H : Graph n} (hn : 3 ≤ n)
    (hm : m ≤ n) (h : H ≤ cube n) (e : 2^n * (4*n-m) ≤ 8 * H.edgeSet.ncard) :
    squareCount H = squareCount (graph n m) ↔
      H.edgeSet.ncard = (graph n m).edgeSet.ncard ∧
      rounded (m/4) (edgeRule H) ∧ MissingRule (edgeRule H) := by
  have v : (2:ℝ)^n * ((4*n-m : ℕ) : ℝ) ≤ 8 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast e
  rw [Nat.cast_sub (by omega : m ≤ 4*n),Nat.cast_mul,Nat.cast_ofNat] at v
  have u : (2:ℝ)^n * (n-(m:ℝ)/4) ≤ 2 * (H.edgeSet.ncard : ℝ) := by linarith only [v]
  have w := equality h (slope_pos (by omega) (show 4*(m/4) ≤ n by omega)) u
  rw [← graph_squares hn hm,← graph_edges hn hm,mul_right_inj' (by norm_num : (8:ℝ) ≠ 0),
    mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),Nat.cast_inj,Nat.cast_inj] at w
  exact w

#print axioms erdos_86_dense_grid
#print axioms erdos_86_three_quarters
#print axioms erdos_86_dense_equality
end Bounds86
