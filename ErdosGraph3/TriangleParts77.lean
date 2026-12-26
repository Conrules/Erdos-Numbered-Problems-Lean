import ErdosGraph3.TriangleExoo

/-!
# Parameters of the order-77 graph

The two independent parts have sizes 35 and 14. The smaller one
contains vertex 76 and thirteen original vertices. The upper
colouring copies the original colours to the shadows.
-/

namespace Bounds1013.Example
open Bounds1011

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

def X (v : V) : Prop := 40 ≤ v.val ∧ v.val < 75
def Y (v : V) : Prop := (75557863725914329000063 : ℕ).testBit v.val = true

instance : DecidablePred X := fun v => inferInstanceAs (Decidable (40 ≤ v.val ∧ v.val < 75))
instance : DecidablePred Y := fun v =>
  inferInstanceAs (Decidable ((75557863725914329000063 : ℕ).testBit v.val = true))

theorem disj : ∀ v : V, X v → Y v → False := by decide +kernel
theorem left : ∀ i j : V, X i → X j → G.Adj i j → False := by decide +kernel
theorem right : ∀ i j : V, Y i → Y j → G.Adj i j → False := by decide +kernel
theorem nx : size X = 35 := by decide +kernel
theorem ny : size Y = 14 := by decide +kernel

def colour (v : V) : Fin 7 := Fin.ofNat 7 ((0x6c0b0100494014c8b136a385a40905808024a00a64589b51c2d204c8a2 >>> (3*v.val)) % 8)

theorem proper : Proper G colour := by
  have h : ∀ i j, G.Adj i j → colour i ≠ colour j := by decide +kernel
  exact fun {i j} => h i j

#print axioms proper
end Bounds1013.Example
