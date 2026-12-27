import ErdosGraph3.Bipartite39
import Mathlib.Data.Fin.VecNotation

/-!
# Three-colour constructions

The symmetric difference tables below can be checked over
the three-element field. Each yields a complete-graph colouring
on three times the number of rows. The twelve-row example gives
the other endpoint for K(2,5). Tensor products may be iterated.
-/

namespace Bounds558
open Finset
variable {N : ℕ}

def ternary6 : Fin 6 → Fin 6 → ZMod 3 := ![
  ![0,0,0,0,0,0],
  ![0,0,1,1,2,2],
  ![0,1,0,2,1,2],
  ![0,1,2,0,2,1],
  ![0,2,1,2,0,1],
  ![0,2,2,1,1,0]]

set_option maxHeartbeats 3500000 in
theorem triple6 : Table ternary6 2 := by
  constructor <;> decide +kernel

theorem design6 : Design (ZMod 3) 2 :=
  ⟨Fin 6,_,ternary6,by rw [Fintype.card_fin,ZMod.card],triple6⟩

def ternary12 : Fin 12 → Fin 12 → ZMod 3 := ![
  ![0,0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,1,1,1,1,2,2,2,2],
  ![0,0,0,1,0,2,2,2,1,1,1,2],
  ![0,0,1,2,2,0,1,2,0,1,2,1],
  ![0,1,0,2,2,1,2,0,2,0,1,1],
  ![0,1,2,0,1,2,0,2,0,2,1,1],
  ![0,1,2,1,2,0,0,1,2,1,0,2],
  ![0,1,2,2,0,2,1,1,1,0,2,0],
  ![0,2,1,0,2,0,2,1,1,2,1,0],
  ![0,2,1,1,0,2,1,0,2,2,0,1],
  ![0,2,1,2,1,1,0,2,1,0,0,2],
  ![0,2,2,1,1,1,2,0,0,1,2,0]]

set_option maxHeartbeats 3500000 in
theorem triple12 : Table ternary12 4 := by
  constructor <;> decide +kernel

theorem design12 : Design (ZMod 3) 4 :=
  ⟨Fin 12,_,ternary12,by rw [Fintype.card_fin,ZMod.card],triple12⟩

theorem three_five_range : Bracket 3 5 37 39 :=
  bracket (fun f => design12.bound (ZMod.card 3) f) three_five

theorem three_three_range : Bracket 3 3 19 21 :=
  bracket (fun f => design6.bound (ZMod.card 3) f) three_upper

theorem ternary_family (a b c : ℕ)
    (f : Forces 3 2 (4*3^a*6^b*12^c+1) N) : 4*3^a*6^b*12^c*3^2+1 ≤ N := by
  have g := ((design12.repeat_right (multiplication _) a).repeat_right design6 b).repeat_right
    design12 c
  rw [ZMod.card,one_mul] at g
  exact g.bound (ZMod.card 3) f

#print axioms triple12
#print axioms three_five_range
#print axioms three_three_range
#print axioms ternary_family
end Bounds558
