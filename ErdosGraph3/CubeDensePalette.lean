import ErdosGraph3.CubeDenseLower

/-!
# Four disjoint lines in the binary three-cube

Each of the four labels occupies two states. The differences
between their endpoints are distinct. A move in one of these
directions preserves the label exactly on the corresponding line.
Two extra differences never preserve a label.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Dense

abbrev State := ZMod 2 × ZMod 2 × ZMod 2

def east : State := (0,0,1)
def north : State := (0,1,0)

def label (x : State) : Fin 4 :=
  if x.1 = 0 then
    if x.2.1 = 0 then (if x.2.2 = 0 then 0 else 2)
    else (if x.2.2 = 0 then 1 else 3)
  else if x.2.1 = 0 then (if x.2.2 = 0 then 0 else 3)
    else (if x.2.2 = 0 then 2 else 1)

def step (i : Fin 4) : State :=
  if i = 0 then (1,0,0) else if i = 1 then (1,0,1)
    else if i = 2 then (1,1,1) else (1,1,0)

theorem double : ∀ x : State, x+x = 0 := by decide

theorem fixed_label : ∀ (x : State) (i : Fin 4), label (x + step i) = label x ↔ label x = i := by
  decide

theorem change_label : ∀ x : State, label (x+east) ≠ label x ∧ label (x+north) ≠ label x := by
  decide

theorem side_letters : step 0 + step 1 = east ∧ step 1 + step 2 = north := by decide

def oneBit (x : State) (c : Fin 4) : ℕ := if label x = c then 1 else 0

theorem horizontal : ∀ (x : State) (c : Fin 4),
    oneBit x c + oneBit (x+east) c + oneBit (x+north) c + oneBit (x+north+east) c = 1 := by
  decide

theorem frequency (x : State) (c : Fin 4) :
    (oneBit x c : ℝ) + oneBit (x+east) c + oneBit (x+north) c +
      oneBit (x+north+east) c = 1 := by exact_mod_cast horizontal x c

end Dense

#print axioms Dense.fixed_label
#print axioms Dense.change_label
#print axioms Dense.horizontal
end Bounds86
