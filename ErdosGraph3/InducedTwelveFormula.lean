import ErdosGraph3.InducedTwelveFifth

/-!
# Erdős 614 through the fifth transition

The correction in the complement takes six successive values.
This gives a single explicit formula on the entire stated range.
-/

noncomputable section
namespace Bounds614.Twelve
open Finset SimpleGraph Real
open scoped Classical

variable {k n : ℕ}

/-- Extra edges of the complement beyond the clique and one edge
per remaining vertex. Check the highest threshold first. -/
def correction (n k : ℕ) : ℕ :=
  if k+(8*k+2*(k%2)+2)/3 ≤ n+3 then 5
  else if 13*k ≤ 4*n+8 ∧ 4*n+8 ≠ 13*k+1 then 4
  else if n ≤ 2*k then 0
  else if 2*n < 5*k then 1
  else if n+1 < 3*k then 2
  else 3

/-- Subtraction is truncated at zero, including for all n ≤ k+1. -/
def answer (n k : ℕ) :=
  n.choose 2 - ((k+1).choose 2 + (n-(k+1)) + correction n k)

lemma split_formula (n k : ℕ) : answer n k =
    if k+Squares.toll k ≤ n+3 then n.choose 2 - (target n k + 5)
    else Boundary.answer n k := by
  unfold answer correction Squares.toll Boundary.answer Subdivision.answer Subdivision.bonus target
  simp only [←Nine.jump]
  split_ifs <;> rfl

theorem through_fifth (p : 3000 ≤ k) (h : 7*n+28 < 27*k) :
    IsLeast (Orders n k) (answer n k) := by
  rw [split_formula]
  split
  · rename_i l
    exact twelve_exact p l h
  exact Wide.extended p (by omega)

/-- Original degree formulation of Erdős 614. For k = 6q+r the fifth
transition occurs at k + 16q + (0,4,6,9,11,14)[r] − 3. -/
theorem erdos614_range (p : 3000 ≤ k) (h : 7*n+28 < 27*k) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
      ∀ S : Finset (Fin n), #S = k+2 → ∃ v : S, k ≤ (G.induce (S : Set (Fin n))).degree v}
      (answer n k) :=
  through_fifth p h

#print axioms split_formula
#print axioms through_fifth
#print axioms erdos614_range
end Bounds614.Twelve
