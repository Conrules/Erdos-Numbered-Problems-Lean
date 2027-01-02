import ErdosGraph3.StarRowsRange
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Exact values in an interval below a prime-power square

Let q=m+1 be odd. For m/2 ≤ r < m and r even, the
construction gives m²+r+q as a lower bound. A graph of
that order avoiding both alternatives would have odd
degree at every vertex of an odd-order graph.
-/

noncomputable section
namespace Bounds552.Rows
open Finset SimpleGraph Real
open scoped Classical

variable {q d n N r k m : ℕ}

theorem exclude {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (i : Even m) (j : Even r) (l : r < m)
    (s : Fintype.card V = m^2+r+(m+1))
    (h : Thin G) (f : ∀ x, m+1 ≤ G.degree x) : False := by
  have u := regular h (by rw [s];ring) l f
  have o : Odd (m+1) := by obtain ⟨a,b⟩ := i; exact ⟨a,by omega⟩
  have v : Even (Fintype.card V) := by
    simpa only [u.red,o,filter_true,card_univ] using G.even_card_odd_degree_vertices
  have t : Even (m^2) := by rw [sq]; exact i.mul_right _
  rw [s] at v
  obtain ⟨a,b⟩ := Even.add_odd (t.add j) o
  obtain ⟨c,d⟩ := v
  omega

theorem exact_star (h : IsPrimePow (m+1)) (i : Even m) (j : Even r)
    (l : r < m) (t : m ≤ 2*r) :
    ramsey (m^2+r) = m^2+r+(m+1) := by
  apply le_antisymm
  · exact ramsey_upper rfl fun _ g f => exclude i j l (Fintype.card_fin _) g f
  rw [← add_assoc]
  apply lower h (by omega)
  · rw [show 2*(m+1)-1 = 2*m+1 by omega]
    nlinarith
  nlinarith

theorem exact_degree (h : IsPrimePow (m+1)) (i : Even m) (j : Even r)
    (l : r < m) (t : m ≤ 2*r) :
    force4 (m^2+r+(m+1)) = m+1 := by
  apply le_antisymm
  · exact force4_upper fun _ g f => exclude i j l (Fintype.card_fin _) g f
  exact threshold h (by omega) (by omega) (by nlinarith) (by nlinarith)
#print axioms exact_degree
#print axioms exclude
#print axioms exact_star
end Bounds552.Rows
