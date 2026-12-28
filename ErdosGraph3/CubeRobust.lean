import ErdosGraph3.CubeTotal
import ErdosGraph3.CubeMany

/-!
# A stable fixed-degree case of Erdős problem 86

The graph H has density at least 1/2 + ε. The symmetric difference
between H and a reference graph K may contain a positive fraction
of the edges of the ambient cube. If K has bounded-degree rules,
then H still contains a positive fraction of all coordinate squares.
Both fractions can be taken independent of the dimension.
The same statement holds for separately symmetric high terms.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph Filter

/-- The fraction of allowable changes and the guaranteed fraction
of geometric squares depend only on the degree cutoff and ε. -/
theorem erdos_86_robust (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → SymmetricAbove d K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨N,t⟩ := exists_nat_gt (5 / ε)
  have hN : 0 < (N : ℝ) := lt_trans (by positivity) t
  have pn : 0 < N := by exact_mod_cast hN
  have p : 5 ≤ (N : ℝ) * ε := ((div_lt_iff₀ he).mp t).le
  let m := N * limit d N + 2
  have l : N * limit d N ≤ m := by unfold m; omega
  have pm : 2 ≤ m := by unfold m; omega
  have u : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have r : 0 < penalty N m := by unfold penalty; positivity
  have w : 0 < (m - (1 : ℝ)) * penalty N m := mul_pos (sub_pos.mpr u) r
  refine ⟨(penalty N m)⁻¹,8 / ((m - (1 : ℝ)) * penalty N m),
    inv_pos.mpr r,div_pos (by norm_num) w,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn H K h k a b e
  have c : penalty N m * edits H K ≤ (n : ℝ) * 2^(n-1) := by
    refine (mul_le_mul_of_nonneg_left e r.le).trans_eq ?_
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ r.ne',one_mul]
  refine ⟨?_,robust_cycle pn pm l hn h k a p b c⟩
  rw [div_mul_eq_mul_div,div_le_iff₀' w,all_squares]
  exact many_squares pn pm l hn h k a p b c

/-- In particular the approximating graph may have arbitrary
direction rules of any fixed algebraic degree. -/
theorem positive_square_fraction (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → DegreeAtMost d K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨δ,η,u,v,b⟩ := erdos_86_robust d ε he
  refine ⟨δ,η,u,v,?_⟩
  filter_upwards [b] with _ t H K h k a
  exact t H K h k a.symmetricAbove

#print axioms erdos_86_robust
#print axioms positive_square_fraction
end Bounds86
