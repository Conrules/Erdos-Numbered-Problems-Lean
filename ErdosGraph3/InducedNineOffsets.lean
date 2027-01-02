import ErdosGraph3.InducedJunctionShare

/-!
# Four integer subdivisions of the complete bipartite graph on two triples

The sums on all 36 rectangles, including the marked-path condition,
are checked by decidable computation in Lean.
-/

noncomputable section
namespace Bounds614.Nine
open Finset SimpleGraph Real
open scoped Classical

open Sum (inl inr)
open Assembly (Witness)
open Subdivision
open Junction (SafeAt share)

abbrev Cell := Fin 3 × Fin 3
abbrev Branch := Fin 3 ⊕ Fin 3

variable {P : Finset Cell} {A : Finset Branch} {j i : Fin 3}
  {k n m t r : ℕ}

def residue (k : ℕ) : Fin 4 := ⟨k%4,Nat.mod_lt _ (by decide)⟩

def extra : Fin 4 → ℕ := ![0,3,5,8]

def mark : Cell := (1,1)

/-- Offsets to be added to floor(k/4). For residue two we include
the extra unit on the marked path whose first internal vertex
will be identified with the vertex of the clique. -/
def delta (r : Fin 4) (a : Cell) : ℕ :=
  if r = 0 then 0
  else if r = 1 then if a.1 = a.2 then 1 else 0
  else if r = 2 then
    if a = mark then 2 else if (a.1 = 0 ↔ a.2 = 0) then 1 else 0
  else if a = (0,0) then 0 else 1

def rectangle (i j : Fin 3) : Finset Cell := (univ.erase i) ×ˢ (univ.erase j)

theorem offsets : ∀ r : Fin 4, ∑ a : Cell, delta r a =
    extra r + if r = 2 then 1 else 0 := by decide

theorem rectangles : ∀ (r : Fin 4) (i j : Fin 3),
    let d := ∑ a ∈ rectangle i j, delta r a
    r.val ≤ d ∧ d ≠ r.val+2 ∧ (r = 2 → mark ∈ rectangle i j → r.val < d) := by
  decide

#print axioms offsets
#print axioms rectangles
end Bounds614.Nine
