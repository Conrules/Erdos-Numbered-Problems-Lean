import ErdosGraph3.BipartiteSums
import Mathlib.Data.Fin.VecNotation

/-!
# A five-colouring of K45 without a monochromatic K(2,3)

Colour the edge xy by the row containing x+y modulo 45.
Each nonzero difference occurs at most twice in each row,
counting ordered pairs. The kernel checks the covering
and all 220 nonzero translate counts.

Compare the K44 construction of 0xAttrition (21 December
2026, PALOMAR-2026-12-21-000054) and the K42 construction at
https://github.com/05oz/certify/tree/main/k42.
-/

namespace Bounds558
open SimpleGraph

def rows45 : Fin 5 → List ℕ := ![
  [2, 7, 11, 12, 13, 15, 22, 28, 40],
  [6, 8, 14, 27, 32, 36, 39, 42, 43],
  [5, 9, 10, 16, 18, 20, 23, 26, 38],
  [0, 1, 17, 19, 25, 31, 34, 41, 44],
  [3, 4, 21, 24, 29, 30, 33, 35, 37]]

set_option maxHeartbeats 4000000 in
theorem check45 : Valid 45 3 rows45 := by
  constructor <;> decide +kernel

theorem avoid45 :
    ∃ C : TopEdgeLabeling (Fin 45) (Fin 5),
      ∀ i, ¬ completeBipartiteGraph (Fin 2) (Fin 3) ⊑ C.labelGraph i := by
  have a := check45.avoid (le_refl 45)
  unfold Forces at a
  obtain ⟨C,h⟩ := not_forall.mp a
  exact ⟨C,not_exists.mp h⟩

theorem erdos558_five {N : ℕ} (h : Forces 5 2 3 N) : 46 ≤ N := check45.lower h

#print axioms check45
#print axioms avoid45
#print axioms erdos558_five
end Bounds558
