import ErdosGraph3.SquaresQuadratic

/-!
# Explicit bounds for the two-square book

For the graph of two 4-cycles with a common edge B₂,
the leading coefficients below are 2−√2 and √2−1.
Compare Theorems 1.2 and 1.5 of Zhao, Cheng, Chi, Győri,
Tompkins and Wang, https://arxiv.org/abs/2604.11366
(2/√11 and 0.468 respectively).
SquaresQuadratic gives the stronger finite inequalities
before replacing the error terms by 14n.
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v w a b d : V}

variable [Fintype V]

variable {S T U : Finset V}

lemma radical :
    (14:ℝ)*factor^2 ≥ 38 ∧ factor*(2-Real.sqrt 2) = 1 ∧
      factor*(Real.sqrt 2-1) = Real.sqrt 2/2 := by
  have e := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have p := Real.sqrt_nonneg 2
  have h : 7/5 ≤ Real.sqrt 2 := by nlinarith
  unfold factor c
  refine ⟨?_,?_,?_⟩ <;> nlinarith

lemma finish {e n p : ℝ} (np : 0 ≤ n) (pp : 0 ≤ p)
    (h : factor^2*e^2 ≤ (factor*p)^2 + 38*n*e) : e ≤ p + 14*n := by
  by_contra! bad
  have ep : 0 < e := by linarith
  have v := mul_le_mul_of_nonneg_right radical.1 (mul_nonneg np ep.le)
  have k : 0 < factor^2 := by have := factor_gt; positivity
  have q : p^2 < e*(e-14*n) := by nlinarith [mul_lt_mul_of_pos_left bad ep]
  linarith only [h,v,mul_lt_mul_of_pos_left q k]

theorem ordinary (no : ¬book ⊑ G) :
    (G.edgeSet.ncard:ℝ) ≤ (2-Real.sqrt 2)*Fintype.card V*Real.sqrt (Fintype.card V) +
      14*Fintype.card V := by
  have t := Real.sq_sqrt (show (0:ℝ) ≤ Fintype.card V by positivity)
  have a : 0 ≤ 2-Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  apply finish (by positivity) (by positivity)
  rw [← mul_assoc,← mul_assoc,radical.2.1,one_mul,mul_pow,t]
  exact (quadratic no).trans_eq (by ring)

theorem bipartite (no : ¬book ⊑ G) (h : G.IsBipartite) :
    (G.edgeSet.ncard:ℝ) ≤ (Real.sqrt 2-1)*Fintype.card V*Real.sqrt (Fintype.card V) +
      14*Fintype.card V := by
  have t := Real.sq_sqrt (show (0:ℝ) ≤ Fintype.card V by positivity)
  have r := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have p := Real.sqrt_nonneg 2
  have a : 0 ≤ Real.sqrt 2-1 := by nlinarith
  apply finish (by positivity) (by positivity)
  rw [← mul_assoc,← mul_assoc,radical.2.2,mul_pow,mul_pow,div_pow,r,t]
  exact (bipartite_sq no h).trans_eq (by ring)

theorem leading_gains :
    2-Real.sqrt 2 < 2/Real.sqrt 11 ∧ Real.sqrt 2-1 < 468/1000 := by
  have h := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have p := Real.sqrt_nonneg 2
  have t := Real.sq_sqrt (show 0 ≤ (11:ℝ) by norm_num)
  have q := Real.sqrt_pos.mpr (show 0 < (11:ℝ) by norm_num)
  have a : 141/100 < Real.sqrt 2 := by nlinarith
  have b : Real.sqrt 11 < 10/3 := by nlinarith
  exact ⟨(lt_div_iff₀ q).mpr (by nlinarith),by nlinarith⟩

#print axioms ordinary
#print axioms bipartite
#print axioms leading_gains
end Bounds766.Squares
