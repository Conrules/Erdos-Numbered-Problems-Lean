import ErdosGraph3.CubeRankBound
import ErdosGraph3.CubeStateLimit

/-!
# An explicit parity-query criterion for many full squares

For every pair i < j choose at most r parity tests on the other
bits. The tests and the Boolean readout may depend on the pair.
On a uniform word the probability of naming the wrong one when
exactly one parallel pair is complete is at most 1/(2N³). No
bound is assumed on the complexity of the edge functions.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {V : Type*} [LinearOrder V] [Fintype V] {N r m : ℕ}
  {f : Rules V} {i j : V} {p : Finset V → Prop}

def Predicts (N r : ℕ) (f : Rules V) (i j : V) :=
  ∃ A : Finset (Finset V), A.card ≤ r ∧ Avoids A i ∧ Avoids A j ∧
    ∃ p, Reads A p ∧ 2 * (N : ℝ)^3 * prob (wrong f i j p) ≤ 1

def PairQueries (N r : ℕ) (f : Rules V) := ∀ i j, i < j → Predicts N r f i j

theorem Predicts.cross (h : Predicts N r f i j) (c : Blind univ f) (lt : i < j)
    (z : 8 * (N : ℝ)^3 * sqRate f i j ≤ 1) : ∃ L, LowCross N (2^r) f i j L := by
  obtain ⟨A,a,u,v,p,e,w⟩ := h
  obtain ⟨L,l,t,y,b⟩ := complete_masks A
  have s : Reads L p := fun x y g => e x y (fun S hs => g S (t hs))
  refine ⟨L,l,y.trans (Nat.pow_le_pow_right (by decide) a),b i u,b j v,?_⟩
  have d := prediction_bound l f i j s
  rw [both_rate c lt] at d
  linarith only [w,z,mul_le_mul_of_nonneg_left d (show (0 : ℝ) ≤ (N : ℝ)^3 by positivity)]

theorem PairQueries.many (h : PairQueries N r f) (b : Blind univ f) (n : 0 < N)
    (s : querySize N r ≤ m) (l : m ≤ Fintype.card V)
    (a : (7 : ℝ)*Fintype.card V ≤ (N : ℝ) * (∑ i, bias f i)) :
    Fintype.card V * ((Fintype.card V : ℝ)-1) ≤
      8 * ((m : ℝ)-1) * m * (N : ℝ)^4 * pairs (sqRate f) univ := by
  let w (i j : V) := 8 * (N : ℝ)^3 * sqRate f i j
  have v : PairAllowance N r univ f w :=
    fun i _ j _ lt z => (h i j lt).cross b lt z
  have y := v.many n s (l.trans_eq card_univ.symm)
    (fun i j => mul_nonneg (by positivity) (sqRate_nn f i j)) (fun i => by simp [w])
    (by rw [card_univ]; exact a)
  have e : pairs w univ = 8 * (N : ℝ)^3 * pairs (sqRate f) univ := by
    simp only [pairs,w,mul_sum]
  rw [card_univ,e] at y
  exact y.trans_eq (by ring)

variable {n : ℕ} {H : Graph n} {ε : ℝ}

theorem query_squares (pn : 0 < N) (pm : querySize N r ≤ m) (l : m ≤ n)
    (h : H ≤ cube n) (c : PairQueries N r (edgeRule H))
    (u : 7 ≤ (N : ℝ) * (2*ε))
    (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    (squareCount (cube n) : ℝ) ≤
      ((m : ℝ)-1) * m * (N : ℝ)^4 * squareCount H := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2)
    (((querySize_ge pn r).trans pm).trans l)
  have y : (7 : ℝ)*n ≤ (N : ℝ) * (∑ i, bias (edgeRule H) i) := by
    refine (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (graph_bias hn h b) (Nat.cast_nonneg _)
  have t := c.many (edge_blind H) pn pm (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at t
  rw [← square_identity H]
  linarith only [all_squares n,mul_le_mul_of_nonneg_left t
    (by positivity : (0 : ℝ) ≤ 2^n)]

theorem erdos_86_queries (pn : 0 < N) (l : querySize N r ≤ n)
    (h : H ≤ cube n) (c : PairQueries N r (edgeRule H))
    (u : 7 ≤ (N : ℝ) * (2*ε))
    (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    cycleGraph 4 ⊑ H := by
  by_contra z
  have w := query_squares pn le_rfl l h c u b
  rw [squareCount_zero z,Nat.cast_zero,mul_zero] at w
  exact (positive_cube_squares ((querySize_ge pn r).trans l)).not_ge w

#print axioms Predicts.cross
#print axioms PairQueries.many
#print axioms query_squares
#print axioms erdos_86_queries
end Bounds86
