import ErdosGraph3.StarMoment

/-!
# Defect five, bounds for the two mixed traces

Write m = d-1. For even m the unpaired degree must be one or
three. Five is excluded by looking across a triangle edge.
The vertices with three unpaired neighbours induce maximum
degree at most three. At each vertex it suffices to estimate
the red graph on at most four remaining defect neighbours.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}

theorem Near.five_level (h : Near G m 5) (large : 5 < m) (ev : Even m) (x : V) :
    #(unpaired G x) = 1 ∨ #(unpaired G x) = 3 := by
  obtain ⟨j,hj⟩ := ev
  obtain ⟨y,xy,no⟩ := h.lighter large x
  obtain ⟨k,a⟩ := h.parity x
  obtain ⟨l,b⟩ := h.parity y
  have u := h.local_bound xy no
  omega

theorem Near.five_first (h : Near G m 5) (large : 5 < m) (ev : Even m) :
    first G = (Fintype.card V : ℝ) + 2* #(heavy G 3) := by
  rw [first_formula (h.five_level large ev) (by decide)]
  push_cast
  ring

theorem Near.five_second (h : Near G m 5) (large : 5 < m) (ev : Even m) :
    second G ≤ 8*(Fintype.card V : ℝ) := by
  rw [second_eq]
  have a (x : V) : inside G (rest G x) ≤ 8 := by
    have b := h.rest_size x
    have u := h.five_level large ev x
    exact h.thin.inside_four (by omega)
  have e := sum_le_sum (s := univ) (fun x _ => a x)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at e
  exact e

theorem Near.five_crowd (h : Near G m 5) (large : 5 < m) (ev : Even m) :
    ((m : ℝ)+1-3)^2 * #(heavy G 3) ≤
      ((Fintype.card V : ℝ) - #(heavy G 3))*(#(heavy G 3)+(m : ℝ)) := by
  have e : (5 : ℝ) < m := by exact_mod_cast large
  apply h.sparse_card (by linarith)
  intro x hx
  have t := h.heavy_neighbors (by decide) hx
  have b := h.five_level large ev x
  exact t.trans (by exact_mod_cast (show #(unpaired G x) ≤ 3 by omega))

#print axioms Near.five_first
#print axioms Near.five_second
#print axioms Near.five_crowd
end Bounds552
