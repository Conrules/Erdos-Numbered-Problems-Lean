import ErdosGraph3.InducedPetersenTest

/-!
# Exact values through the sixth transition of Erdős 614

A weighted Petersen graph and the rank-six packing bound give
the same threshold for all residue classes. The full range here
is k ≥ 3000 and 17n+85 < 71k.
-/

noncomputable section
namespace Bounds614.Petersen
open Finset SimpleGraph Real
open scoped Classical

variable {k n : ℕ}

theorem fifth (p : 3000 ≤ k) (h : n+4 < 4*k) : IsLeast (Orders n k) (Twelve.answer n k) := by
  by_cases u : 7*n+28 < 27*k
  · exact Twelve.through_fifth p u
  have e : k + Squares.toll k ≤ n+3 := by unfold Squares.toll; omega
  rw [Twelve.split_formula,if_pos e]
  apply Assembly.minimal (Twelve.twelve_witness (by omega) e)
  intro G a
  simpa using Packing.sixth_barrier a p (by simpa)

theorem sixth (p : 3000 ≤ k) (l : 4*k ≤ n+4) (h : 17*n+85 < 71*k) :
    IsLeast (Orders n k) (n.choose 2 - (target n k + 6)) := by
  apply Assembly.minimal (petersen_witness (by omega) l)
  intro G a
  simpa using Packing.seventh_barrier a p (by simpa)

/-- The correction is added to the clique and pendant edges
in the complement. Read the two highest thresholds first. -/
def correction (n k : ℕ) : ℕ :=
  if 4*k ≤ n+4 then 6
  else if k+(8*k+2*(k%2)+2)/3 ≤ n+3 then 5
  else if 13*k ≤ 4*n+8 ∧ 4*n+8 ≠ 13*k+1 then 4
  else if n ≤ 2*k then 0
  else if 2*n < 5*k then 1
  else if n+1 < 3*k then 2
  else 3

def answer (n k : ℕ) :=
  n.choose 2 - ((k+1).choose 2 + (n-(k+1)) + correction n k)

theorem through_sixth (p : 3000 ≤ k) (h : 17*n+85 < 71*k) :
    IsLeast (Orders n k) (answer n k) := by
  rw [answer,correction]
  split
  · rename_i l
    exact sixth p l h
  exact fifth p (by omega)

/-- The degree formulation of Erdős 614. The sixth jump is at 4k−4. -/
theorem erdos614_range (p : 3000 ≤ k) (h : 17*n+85 < 71*k) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
      ∀ S : Finset (Fin n), #S = k+2 → ∃ v : S, k ≤ (G.induce (S : Set (Fin n))).degree v}
      (answer n k) :=
  through_sixth p h

#print axioms fifth
#print axioms sixth
#print axioms through_sixth
#print axioms erdos614_range
end Bounds614.Petersen
