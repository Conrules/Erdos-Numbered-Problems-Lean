import ErdosGraph3.TriangleDenseCert
import ErdosGraph3.TriangleCone
import ErdosGraph3.TriangleSeed

/-!
# A 40-vertex, 215-edge witness with independent sides of sizes 13 and 11

We verify the graph and the two sets directly. The last vertex
has every vertex of the range 26 to 38 as a neighbour.
-/

namespace Bounds1011.Dense
open SimpleGraph

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

abbrev V := Fin 40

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

def X (v : V) : Prop := (549688705024 : ℕ).testBit v.val = true
def Y (v : V) : Prop := (549776897560 : ℕ).testBit v.val = true

instance : DecidablePred X := fun v =>
  inferInstanceAs (Decidable ((549688705024 : ℕ).testBit v.val = true))
instance : DecidablePred Y := fun v =>
  inferInstanceAs (Decidable ((549776897560 : ℕ).testBit v.val = true))

theorem apex : ∀ v : V, 26 ≤ v.val → v.val < 39 → G.Adj 39 v := by decide +kernel
theorem disj : ∀ v : V, X v → Y v → False := by decide +kernel
theorem left : ∀ i j : V, X i → X j → G.Adj i j → False := by decide +kernel
theorem right : ∀ i j : V, Y i → Y j → G.Adj i j → False := by decide +kernel
theorem nx : size X = 13 := by decide +kernel
theorem ny : size Y = 11 := by decide +kernel
theorem pairs : darts G = 430 := by decide +kernel

theorem free : Tri G := by
  have h : ∀ i j : V, link i j → row i.val &&& row j.val = 0 := by decide +kernel
  intro i j k e f g
  have ht := congrArg (fun a : ℕ => a.testBit k.val) (h i j e)
  change (row i.val).testBit k.val = true at f
  change (row j.val).testBit k.val = true at g
  simp [Nat.testBit_and, f, g] at ht

theorem six : Needs G 5 :=
  Cone.obstruction (n := 39) (row := row) (full := full)
    (fun _ _ e => e) apex (by decide) (by decide +kernel) small start all_rows

theorem seed : Seed 5 40 215 13 11 :=
  ⟨V, inferInstance, G, inferInstance, X, Y, inferInstance, inferInstance, free,
    six, left, right, disj, Fintype.card_fin _, pairs, nx, ny⟩

/-- A proper six-colouring, recorded in base eight. -/
def colour (v : V) : Fin 6 :=
  Fin.ofNat 6 ((0x5aa8a6532d23084400942d9054058 >>> (3*v.val)) % 8)

theorem proper : Proper G colour := by
  have h : ∀ i j, G.Adj i j → colour i ≠ colour j := by decide +kernel
  exact fun {i j} => h i j

#print axioms seed
end Bounds1011.Dense
