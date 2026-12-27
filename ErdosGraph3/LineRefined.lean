import ErdosGraph3.LineThree
import ErdosGraph3.LineSeparation

/-!
# For line diameter three the coefficient is at most 1.49

Erdős #934. A graph with positive degree bound d and at least
⌈149d³/100⌉ edges contains two edges with all four endpoint
distances at least three. The improvement on LineThree uses
the signs of two neighbours outside the support of a common
centre. See LineOpposite, LineSpread and LineDriftBound.

The support method is based on C. Davis's walk argument at
github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-934-line-diameter/GAP.md.
The constant still exceeds the known lower coefficient 253/225
(arXiv:2607.02698). The sharp value remains undetermined.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

open SimpleGraph

theorem diameter_three_149 {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (hd : 0 < d)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ d)
    (h : ¬ HasFarEdges G 3) :
    100 * G.edgeSet.ncard < 149 * d^3 := by
  by_contra! many
  have mpos : 0 < G.edgeSet.ncard := by
    have ht : 0 < 149*d^3 := by positivity
    omega
  have vpos : 0 < vol G := by unfold vol; positivity
  obtain ⟨r⟩ := root_of_vol G vpos
  have hc (x : V) : deg G x ≤ (d : ℝ) := Nat.cast_le.mpr (cap x)
  have hm : (d:ℝ)^3 ≤ ceilingRatio*vol G := by
    have hs : 149*(d:ℝ)^3 ≤ 100*G.edgeSet.ncard := by exact_mod_cast many
    unfold ceilingRatio vol
    linarith only [hs]
  obtain ⟨B⟩ := r.screen_at (by norm_num [ceilingRatio]) hc hm (near_of_not_far h)
  exact B.impossible49

theorem far_three_149 {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (hd : 0 < d)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ d)
    (many : (149*d^3+99)/100 ≤ G.edgeSet.ncard) :
    HasFarEdges G 3 := by
  by_contra bad
  have := diameter_three_149 G hd cap bad
  omega

theorem h_three_149 (d : ℕ) (hd : 0 < d) :
    h 3 d ≤ (149*d^3+99)/100 := by
  unfold h
  apply Nat.sInf_le
  exact fun _ G cap many => far_three_149 G hd cap many

theorem comparison_149 : (149:ℝ)/100 < 250/167 := by norm_num

#print axioms diameter_three_149
#print axioms far_three_149
#print axioms h_three_149
#print axioms comparison_149
end Bounds934
