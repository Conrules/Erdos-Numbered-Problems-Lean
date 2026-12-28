import ErdosGraph3.CubeWindowPredict
import ErdosGraph3.CubeStateGraph

/-!
# From many directional violations to cycles in a graph

It suffices for every large set of directions to contain a
subcollection on which the three-interval predictors work.
The exterior bits may be used without restriction. The bound
is quantitative and counts coordinate squares, not copies
with ordered axes or a distinguished starting edge.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window
open SimpleGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V}
  {f : Rules V} {N R : ℕ}

def Supply (N R : ℕ) (I : Finset V) (f : Rules V) :=
  ∀ J ⊆ I, R ≤ J.card → ∃ S ⊆ J, depthLimit N ≤ S.card ∧ Predict N S f

def weight (N : ℕ) (f : Rules V) (i j : V) := (N : ℝ)^2 * sqRate f i j

theorem Supply.bounded (a : Supply N R I f) (b : Blind I f) (p : 0 < N) :
    Bounded N R I f (weight N f) := by
  intro J t r z
  by_contra! e
  obtain ⟨S,u,l,h⟩ := a J t e.le
  have v := h.budget p S Subset.rfl (fun i hi j hj => z i (u hi) j (u hj))
  exact (sparse p (fun i hi => b i (t (u hi))) v (r.restrict u)).not_ge l

theorem rates (p : 0 < N) (a : Bounded N R I f (weight N f))
    (l : N*(2*R) ≤ I.card) (u : 12*(I.card : ℝ) ≤ N * (∑ i ∈ I, bias f i)) :
    (I.card : ℝ)^2 ≤ 4*(N : ℝ)^4*R*pairs (sqRate f) I := by
  have t := a.many p (fun i j => mul_nonneg (sq_nonneg _) (sqRate_nn f i j)) l u
  have e : pairs (weight N f) I = (N : ℝ)^2 * pairs (sqRate f) I := by
    simp only [pairs,weight,mul_sum]
  rw [e] at t
  exact t.trans_eq (by ring)

variable {n : ℕ} {H : Graph n} {ε : ℝ}

theorem graph (p : 0 < N) (a : Bounded N R univ (edgeRule H) (weight N (edgeRule H)))
    (hn : 0 < n) (l : N*(2*R) ≤ n) (h : H ≤ cube n) (u : 6 ≤ (N : ℝ)*ε)
    (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    (2 : ℝ)^n * (n : ℝ)^2 ≤ 4 * (N : ℝ)^4 * R * squareCount H := by
  have z : 12*(n : ℝ) ≤ N * (∑ i, bias (edgeRule H) i) := by
    linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left (graph_bias hn h e) (Nat.cast_nonneg (α := ℝ) N)]
  have t := rates p a (by simpa using l) (by simpa using z)
  rw [card_univ,Fintype.card_fin] at t
  rw [← square_identity H,mul_left_comm _ ((2 : ℝ)^n)]
  exact mul_le_mul_of_nonneg_left t (by positivity)

theorem conclusions (z : (2 : ℝ)^n * (n : ℝ)^2 ≤ 4 * (N : ℝ)^4 * R * squareCount H)
    (hn : 0 < n) :
    2*(squareCount (cube n) : ℝ) ≤ (N : ℝ)^4 * R * squareCount H ∧ cycleGraph 4 ⊑ H := by
  constructor
  · linarith only [z,all_squares n,show 0 ≤ (2 : ℝ)^n*n by positivity]
  · by_contra q
    rw [squareCount_zero q,Nat.cast_zero,mul_zero] at z
    exact z.not_gt (by positivity)

end Window

open SimpleGraph
variable {N n : ℕ} {H : Graph n} {ε : ℝ}

theorem erdos_86_three_intervals (p : 0 < N) (l : Window.size N ≤ n) (h : H ≤ cube n)
    (a : Window.Predict N univ (edgeRule H)) (u : 6 ≤ (N : ℝ)*ε)
    (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    2*(squareCount (cube n) : ℝ) ≤ (N : ℝ)^4 * Window.depthLimit N * squareCount H ∧
      cycleGraph 4 ⊑ H := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) ((Window.size_ge p).trans l)
  exact Window.conclusions (Window.graph p ((a.budget p).bounded p (edge_blind H)) hn l h u e) hn

#print axioms Window.Supply.bounded
#print axioms Window.graph
#print axioms erdos_86_three_intervals
end Bounds86
