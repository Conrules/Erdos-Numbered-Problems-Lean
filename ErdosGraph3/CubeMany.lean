import ErdosGraph3.CubeSquares
import ErdosGraph3.CubeGraph

/-!
# Robust supersaturation for Erdős 86

If H is within a small positive fraction of edge edits of a graph K
whose high coefficient layers are separately symmetric, excess
density in H forces a positive fraction of all coordinate squares
in H. No cycle condition is imposed on K. All constants are
explicit and independent of the ambient dimension.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {n d m N : ℕ} {ε : ℝ} {H K : Graph n}

theorem large_bias (hn : 0 < n) (h : H ≤ cube n) (p : 5 ≤ (N : ℝ) * ε)
    (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    10 * (n : ℝ) ≤ (N : ℝ) * (∑ i, bias (edgeRule H) i) := by
  have v := edge_identity h
  have c := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 4 * N by positivity)
  have t := mul_le_mul_of_nonneg_right p (show (0 : ℝ) ≤ 4 * n * 2^(n-1) by positivity)
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2^n by positivity)).mp
  have e : (2 : ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [e] at v ⊢
  linear_combination c + t - (N : ℝ) * v

theorem small_edits (hn : 0 < n) (h : H ≤ cube n) (k : K ≤ cube n)
    (c : penalty N m * edits H K ≤ (n : ℝ) * 2^(n-1)) :
    penalty N m * (∑ i, err (edgeRule H) (edgeRule K) i) ≤ n := by
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2^n by positivity)).mp
  rw [mul_left_comm,edit_identity h k]
  have e : (2 : ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [e]
  linarith only [c]

theorem near_approximable (H : Graph n) (a : SymmetricAbove d K) (m : ℕ) :
    Approximable d m univ (edgeRule H) (err (edgeRule H) (edgeRule K)) := by
  obtain ⟨b,t,e⟩ := a
  intro J j _
  exact ⟨edgeRule K,by rw [e]; exact t.fits j,le_rfl⟩

theorem many_squares (pn : 0 < N) (pm : 2 ≤ m) (l : N * limit d N ≤ m) (u : m ≤ n)
    (h : H ≤ cube n) (k : K ≤ cube n) (a : SymmetricAbove d K)
    (p : 5 ≤ (N : ℝ) * ε) (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ))
    (c : penalty N m * edits H K ≤ (n : ℝ) * 2^(n-1)) :
    (2 : ℝ)^n * n * (n - (1 : ℝ)) ≤ (m - (1 : ℝ)) * penalty N m * squareCount H := by
  have hn : 0 < n := by omega
  have card : (univ : Finset (Fin n)).card = n := by simp
  have v := force_squares pn pm l (u.trans_eq card.symm) (near_approximable H a m)
    (by rw [card]; exact large_bias hn h p b) (by rw [card]; exact small_edits hn h k c)
  rw [card] at v
  rw [← square_identity,mul_left_comm _ ((2 : ℝ)^n),mul_assoc ((2 : ℝ)^n)]
  exact mul_le_mul_of_nonneg_left v (by positivity)

theorem robust_cycle (pn : 0 < N) (pm : 2 ≤ m) (l : N * limit d N ≤ m) (u : m ≤ n)
    (h : H ≤ cube n) (k : K ≤ cube n) (a : SymmetricAbove d K)
    (p : 5 ≤ (N : ℝ) * ε) (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ))
    (c : penalty N m * edits H K ≤ (n : ℝ) * 2^(n-1)) :
    cycleGraph 4 ⊑ H := by
  by_contra q
  have v := many_squares pn pm l u h k a p b c
  rw [squareCount_zero q,Nat.cast_zero,mul_zero] at v
  have t : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact (not_lt_of_ge v) (mul_pos (by positivity) (sub_pos.mpr t))

#print axioms many_squares
#print axioms robust_cycle
end Bounds86
