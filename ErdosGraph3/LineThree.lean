import ErdosGraph3.LineModel
import ErdosGraph3.LineUpper

/-!
# An upper bound at line diameter three, Erdős #934

For a finite graph of maximum degree at most d with d positive,
if any two edges have endpoints within distance two then
167 times the number of edges is strictly less than 250d³.
Equivalently h₃(d) is at most the ceiling of 250d³/167.
Neither regularity nor a girth condition is assumed.

The coefficient 250/167 improves on 9600/6401 in the three-step
case of C. Davis's walk estimate. See
github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-934-line-diameter/GAP.md.
For the earlier general upper bound see arXiv:2103.11898.
For the lower bound at t = 3 see arXiv:2607.02698.
This does not determine the sharp coefficient or the function h.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

open SimpleGraph

theorem line_diameter_three {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (hd : 0 < d)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ d)
    (h : ¬ HasFarEdges G 3) :
    167 * G.edgeSet.ncard < 250 * d^3 := by
  by_contra! many
  have mpos : 0 < G.edgeSet.ncard := by
    have ht : 0 < 250*d^3 := by positivity
    omega
  have vpos : 0 < vol G := by unfold vol; positivity
  obtain ⟨r⟩ := root_of_vol G vpos
  have hc (x : V) : deg G x ≤ (d : ℝ) := Nat.cast_le.mpr (cap x)
  have hm : (d:ℝ)^3 ≤ p*vol G := by
    have hs : 250*(d:ℝ)^3 ≤ 167*G.edgeSet.ncard := by exact_mod_cast many
    unfold p vol
    linarith only [hs]
  obtain ⟨B⟩ := r.screen hc hm (near_of_not_far h)
  exact B.impossible

theorem far_three {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) (hd : 0 < d)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ d)
    (many : (250*d^3+166)/167 ≤ G.edgeSet.ncard) :
    HasFarEdges G 3 := by
  by_contra bad
  have := line_diameter_three G hd cap bad
  omega

def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

theorem h_three (d : ℕ) (hd : 0 < d) :
    h 3 d ≤ (250*d^3+166)/167 := by
  unfold h
  apply Nat.sInf_le
  exact fun _ G cap many => far_three G hd cap many

theorem coefficient : (250:ℝ)/167 < 9600/6401 := by norm_num

#print axioms line_diameter_three
#print axioms far_three
#print axioms h_three
#print axioms coefficient
end Bounds934
