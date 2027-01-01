import ErdosGraph3.ChromaLocalBudget

/-!
# A finite lower bound for graphs with few missing edges

For n ≥ 6 the clique correction is the same as in the proof
for problem 1029. A convenient linear estimate loses at most
4d log n more in the coefficient of the exponential.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

variable [Fintype V]

theorem finite_bound (e : Fintype.card V = n) (u : n.choose 2 ≤ #G.edgeFinset + d)
    (p : 6 ≤ n) :
    2 + scale n * (n-correction n) * exp (-loss n d) < (diagonalGraphRamsey G:ℝ) := by
  have m := order G
  rw [e] at m
  have b : (6:ℝ) ≤ diagonalGraphRamsey G := by exact_mod_cast p.trans m
  by_contra! h
  have t : 0 < scale n * (n-correction n) * exp (-loss n d) := by linarith
  have r : correction n < n := sub_pos.mp (pos_of_mul_pos_right
    (pos_of_mul_pos_left t (exp_pos _).le) (scale_pos _).le)
  have j : ((diagonalGraphRamsey G-2:ℕ):ℝ) ≤
      scale n * (n-correction n) * exp (-loss n d) := by
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
    linarith
  exact (Nat.lt_irrefl _) (criterion e u (by omega) (correction_ge (by exact_mod_cast p)) r le_rfl j)

omit [Fintype V] in
lemma discount (p : 6 ≤ n) :
    (n:ℝ)-correction n-4*d*log n ≤ (n-correction n) * exp (-loss n d) := by
  have l : 6 ≤ (n:ℝ) := by exact_mod_cast p
  have w : 0 ≤ log n := log_nonneg (by linarith)
  have v := correction_ge l
  have t : 0 ≤ 4*(d:ℝ)*log n := by positivity
  rcases le_or_gt (correction n) (n:ℝ) with r|r
  · have b : (n-correction n)*loss n d ≤ 4*d*log n := by
      rw [loss,Nat.cast_sub (by omega),Nat.cast_ofNat,← mul_div_assoc,
        div_le_iff₀ (by linarith : (0:ℝ) < n-2)]
      linarith only [mul_le_mul_of_nonneg_right
        (show (n:ℝ)-correction n ≤ 2*(n-2) by linarith) (show 0 ≤ 2*(d:ℝ)*log n by positivity)]
    linarith only [b,mul_le_mul_of_nonneg_left (add_one_le_exp (-loss n d)) (sub_nonneg.mpr r)]
  have y : exp (-loss n d) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold loss;positivity))
  linarith only [t,mul_le_mul_of_nonpos_left y (sub_nonpos.mpr r.le)]

theorem linear (e : Fintype.card V = n) (u : n.choose 2 ≤ #G.edgeFinset + d)
    (p : 6 ≤ n) :
    2 + scale n * (n-correction n-4*d*log n) < (diagonalGraphRamsey G:ℝ) := by
  refine lt_of_le_of_lt ?_ (finite_bound e u p)
  rw [mul_assoc (scale n)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (discount p) (scale_pos _).le) _

#print axioms finite_bound
#print axioms discount
#print axioms linear
end Bounds87.Dense
