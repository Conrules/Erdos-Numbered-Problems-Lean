import ErdosGraph3.TriangleFortyFourCert
import ErdosGraph3.TriangleCone
import ErdosGraph3.TriangleSeed

/-!
# A 44-vertex, 232-edge witness with independent sides of sizes 20 and 11

We verify the graph and the two sets directly. The last vertex
has every vertex of the range 23 to 42 as a neighbour.
-/

namespace Bounds1011.FortyFour
open SimpleGraph

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

abbrev V := Fin 44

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

def X (v : V) : Prop := (8796084633600 : ℕ).testBit v.val = true
def Y (v : V) : Prop := (8796094894538 : ℕ).testBit v.val = true

instance : DecidablePred X := fun v =>
  inferInstanceAs (Decidable ((8796084633600 : ℕ).testBit v.val = true))
instance : DecidablePred Y := fun v =>
  inferInstanceAs (Decidable ((8796094894538 : ℕ).testBit v.val = true))

theorem apex : ∀ v : V, 23 ≤ v.val → v.val < 43 → G.Adj 43 v := by decide +kernel
theorem disj : ∀ v : V, X v → Y v → False := by decide +kernel
theorem left : ∀ i j : V, X i → X j → G.Adj i j → False := by decide +kernel
theorem right : ∀ i j : V, Y i → Y j → G.Adj i j → False := by decide +kernel
theorem nx : size X = 20 := by decide +kernel
theorem ny : size Y = 11 := by decide +kernel
theorem pairs : darts G = 464 := by decide +kernel

theorem free : Tri G := by
  have h : ∀ i j : V, link i j → row i.val &&& row j.val = 0 := by decide +kernel
  intro i j k e f g
  have ht := congrArg (fun a : ℕ => a.testBit k.val) (h i j e)
  change (row i.val).testBit k.val = true at f
  change (row j.val).testBit k.val = true at g
  simp [Nat.testBit_and, f, g] at ht

theorem six : Needs G 5 :=
  Cone.obstruction (n := 43) (row := row) (full := full)
    (fun _ _ e => e) apex (by decide) (by decide +kernel) small start all_rows

theorem seed : Seed 5 44 232 20 11 :=
  ⟨V, inferInstance, G, inferInstance, X, Y, inferInstance, inferInstance, free,
    six, left, right, disj, Fintype.card_fin _, pairs, nx, ny⟩

#print axioms seed
end Bounds1011.FortyFour
