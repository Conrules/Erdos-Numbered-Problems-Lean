import ErdosGraph3.TriangleBounds
import ErdosGraph3.TriangleData

/-!
# Direct checks on the 43-vertex witness

The two distinguished independent sets, of sizes 20 and 9, need
not induce a complete bipartite graph. Their sizes and the total
edge count suffice for the expansion argument.
-/

namespace Bounds1011.Base
open SimpleGraph

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

abbrev V := Fin 43

def link (i j : V) : Prop := (row i.val).testBit j.val = true
instance linkDec : DecidableRel link :=
  fun i j => inferInstanceAs (Decidable ((row i.val).testBit j.val = true))

def G : SimpleGraph V where
  Adj := link
  symm := by
    have h : ∀ i j : V, link i j → link j i := by decide +kernel
    exact ⟨h⟩
  loopless := ⟨by
    have h : ∀ i : V, ¬ link i i := by decide +kernel
    exact h⟩

instance : DecidableRel G.Adj := linkDec

def X (v : V) : Prop := 22 ≤ v.val ∧ v.val < 42
def Y (v : V) : Prop := v.val = 42 ∨ (1163594 : ℕ).testBit v.val = true

instance : DecidablePred X := fun v => inferInstanceAs (Decidable (22 ≤ v.val ∧ v.val < 42))
instance : DecidablePred Y := fun v =>
  inferInstanceAs (Decidable (v.val = 42 ∨ (1163594 : ℕ).testBit v.val = true))

theorem apex : ∀ v : V, X v → G.Adj 42 v := by decide +kernel
theorem disj : ∀ v : V, X v → Y v → False := by decide +kernel
theorem left : ∀ i j : V, X i → X j → G.Adj i j → False := by decide +kernel
theorem right : ∀ i j : V, Y i → Y j → G.Adj i j → False := by decide +kernel
theorem nx : size X = 20 := by decide +kernel
theorem ny : size Y = 9 := by decide +kernel
theorem pairs : darts G = 446 := by decide +kernel

theorem free : Tri G := by
  have h : ∀ i j : V, link i j → row i.val &&& row j.val = 0 := by decide +kernel
  intro i j k e f g
  have ht := congrArg (fun a : ℕ => a.testBit k.val) (h i j e)
  change (row i.val).testBit k.val = true at f
  change (row j.val).testBit k.val = true at g
  simp [Nat.testBit_and, f, g] at ht

#print axioms free
#print axioms pairs
end Bounds1011.Base
