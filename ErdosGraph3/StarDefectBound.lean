import ErdosGraph3.StarDefectSquare

/-!
# The degree obstruction one past a square

At order m(m+1)+2, the link has at least six vertices.
This rules out m=2,3,4. The alternating-link argument handles
m=5, and the trace divisibility bound handles all m≥6.
-/

noncomputable section
namespace Bounds552.Defect
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z : V}

theorem obstruction (h : Near G m 1) (l : 0 < m) : False := by
  by_cases large : 6 ≤ m
  · exact h.impossible_tiny large le_rfl
  obtain ⟨p⟩ := pairing h l
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [h.size]; omega)
  have s := size h x
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (L G x) by omega)
  have a := p.minimum i
  have b : m = 5 := by omega
  exact no_five (b ▸ h)

theorem no_graph (l : 1 < m) (sz : Fintype.card V = m^2+m+2) (h : Thin G)
    (f : ∀ x, m+1 ≤ G.degree x) : False :=
  obstruction (regular h (by rw [sz];ring) l f) (by omega)

theorem degree_bound (l : 1 < m) : force4 (m^2+m+2) ≤ m+1 :=
  force4_upper fun _ h f => no_graph l (Fintype.card_fin _) h f

theorem upper (l : 1 < m) : ramsey (m^2+1) ≤ m^2+m+2 :=
  ramsey_upper (d := m+1) (by omega) fun _ h f => no_graph l (Fintype.card_fin _) h f

theorem case_five : ramsey 26 ≤ 32 := upper (m := 5) (by decide)
#print axioms obstruction
#print axioms no_graph
#print axioms degree_bound
#print axioms upper
#print axioms case_five
end Bounds552.Defect
