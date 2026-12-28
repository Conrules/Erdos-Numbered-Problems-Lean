import ErdosGraph3.CubePatternGraph

/-!
# Erdős 86 for polynomial-size XORs of conjunctions

For each fixed exponent d+1, a polynomial total number of signed
conjunctions across all directions suffices. The asymptotic result
does not require bounded algebraic degree. The stronger form allows
additional high layers symmetric about each pivot, constant-fraction
edit error, and counts a positive fraction of all coordinate squares.
The two fractions depend on d and ε but not on the polynomial's
leading constant A. The dimension threshold may depend on A.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph Filter

theorem positive_cube_squares {n : ℕ} (hn : 2 ≤ n) : 0 < (squareCount (cube n) : ℝ) := by
  have t : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have p : 0 < (2 : ℝ)^n * n * (n - (1 : ℝ)) := mul_pos (by positivity) (sub_pos.mpr t)
  linarith only [all_squares n,p]

theorem erdos_86_patterns (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → WithPatterns d A K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨L,t⟩ := exists_nat_gt (5 / ε)
  have hL : 0 < (L : ℝ) := lt_trans (by positivity) t
  have pl : 0 < L := by exact_mod_cast hL
  have p : 5 ≤ (L : ℝ) * ε := ((div_lt_iff₀ he).mp t).le
  let N := 2*L
  have pn : 0 < N := by unfold N; omega
  let m := N * limit d N + 2*(d+1)
  have l : N * limit d N ≤ m := by unfold m; omega
  have pm : d+1 < m := by unfold m; omega
  have u : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have r : 0 < penalty N m := by unfold penalty; positivity
  have w : 0 < (m - (1 : ℝ)) * penalty N m := mul_pos (sub_pos.mpr u) r
  have py : 0 < 8 / ((m - (1 : ℝ)) * penalty N m) := div_pos (by norm_num) w
  refine ⟨(penalty N m)⁻¹,_,inv_pos.mpr r,py,?_⟩
  intro A ha
  obtain ⟨B,v⟩ := exists_nat_gt (Formula.cutoff N m (d+1) A)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop B] with n hn hb H K h k a b e
  have z : 2*(d+1) ≤ n := by unfold m at hn; omega
  have c : penalty N m * edits H K ≤ (n : ℝ) * 2^(n-1) := by
    refine (mul_le_mul_of_nonneg_left e r.le).trans_eq ?_
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ r.ne',one_mul]
  have y := large_bias (show 0 < n by omega) h p b
  have x : 12 * (n : ℝ) ≤ (N : ℝ) * (∑ i, bias (edgeRule H) i) := by
    dsimp only [N]
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [y,Nat.cast_nonneg (α := ℝ) n]
  have g := pattern_squares pn ha pm hn z l (v.le.trans (Nat.cast_le.mpr hb)) h k a x c
  rw [← div_le_iff₀' w,← div_mul_eq_mul_div] at g
  have q := lt_of_lt_of_le (mul_pos py (positive_cube_squares (by omega : 2 ≤ n))) g
  exact ⟨g,cycle_of_positive_squares (by exact_mod_cast q)⟩

theorem erdos_86_polynomial_size (d : ℕ) (A : ℝ) (ha : 0 ≤ A)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ cube n → (∃ T : Formula (Fin n), edgeRule H = T.rule ∧
        (T.size : ℝ) ≤ A * (n : ℝ)^(d+1)) →
      (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H := by
  obtain ⟨δ,η,hδ,_,t⟩ := erdos_86_patterns d ε he
  filter_upwards [t A ha] with n v H h r b
  obtain ⟨T,e,u⟩ := r
  exact (v H H h h (WithPatterns.zero_background e u) b
    (by rw [edits_zero,Nat.cast_zero]; positivity)).2

#print axioms erdos_86_patterns
#print axioms erdos_86_polynomial_size
end Bounds86
