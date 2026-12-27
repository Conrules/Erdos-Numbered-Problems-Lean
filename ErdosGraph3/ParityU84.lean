import ErdosGraph3.ParityRegister

/-!
# A cover on 43 vertices

The underlying graph uses the construction of OpenAI Codex and
Cinna Davis with adjusted independent sets. As in TriangleData, the
first 22 vertices induce row 45 of the order-22 catalogue. Compared
with TriangleData, the mask at vertex 29 changes from 794661 to
795172. No classification result is used.
https://itsdavis.com/solved-conjectures/results/erdos-1011/
https://arxiv.org/abs/1707.07581

The nonempty groups, using zero-based vertex indices, are
* {0, 13}
* {7, 20}
* {11, 21}

The last zone is central. All the requirements on the zones are
checked against the adjacency rows. Each record has the zone
for its positive side at bit 140 and the negative one at bit 144.
-/

namespace Bounds1013.Parity.U84
open Bounds1011 SimpleGraph
abbrev V := Fin 43
abbrev I := Fin 4

set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def row (i : ℕ) : ℕ :=
  (0xfffff00000200001c28484000030d0c080000542029000009860120000124d204000024884a800004490b10000066068200000ca248400001892a080000238295000003880160000061112400000c12248000014082b000002494860000031405c000004a322800000688330000004842dfc00009290b078006280550ef80010941c1cc45124064254841d000684e41a0426b0204082ac2a021088900033b828683e11001210b0f004320b4000832922908109881a20c8048562181460e000c50164e200209094029a91242c28a0884a32203105902548301e04705280841a40a4a0004ef092c0 >>> (43*i)) % 8796093022208

def edge (i j : V) : Prop := (row i.val).testBit j.val = true

instance edgeDec : DecidableRel edge :=
  fun i j => inferInstanceAs (Decidable ((row i.val).testBit j.val = true))

def graph : SimpleGraph V where
  Adj := edge
  symm := by
    have h : ∀ i j, edge i j → edge j i := by decide +kernel
    exact ⟨h⟩
  loopless := ⟨by
    have h : ∀ i, ¬edge i i := by decide +kernel
    exact h⟩

instance : DecidableRel graph.Adj := edgeDec

def plain (x : V) : Bool := (0x7ffffcfd77e : ℕ).testBit x.val

def group (i : I) : ℕ :=
  (0x802000000008004000000002001 >>> (43*i.val)) % 8796093022208

def bits (i : I) : ℕ :=
  (0xfffff9faefd01ff79b697a7c3fecebf87ff900f252f >>> (43*i.val)) % 8796093022208

def zone (i : I) (x : V) : Prop := (bits i).testBit x.val = true

instance (i : I) : DecidablePred (zone i) :=
  fun x => inferInstanceAs (Decidable ((bits i).testBit x.val = true))

def apart (i j : I) : Prop := group i &&& group j = 0

instance : DecidableRel apart := fun i j =>
  inferInstanceAs (Decidable (group i &&& group j = 0))

theorem member : ∀ i x, plain x = false → zone i x → (group i).testBit x.val :=
  by decide +kernel

def L : Cover I V where
  G := graph
  plain := plain
  zone := zone
  apart := apart
  hub := 3
  central := by decide +kernel
  vacant := by decide +kernel
  empty := by decide +kernel
  far := by
    have h : ∀ i x, plain x = false → zone i x → row x.val &&& bits i = 0 :=
      by decide +kernel
    intro i x y hp hz he hy
    have ht := congrArg (fun a : ℕ => a.testBit y.val) (h i x hp hz)
    change (row x.val).testBit y.val = true at he
    change (bits i).testBit y.val = true at hy
    simp [Nat.testBit_and,he,hy] at ht
  split := by
    have h : ∀ i j, ¬apart i j → ∀ x, plain x = false → zone i x →
        row x.val &&& group j = 0 := by decide +kernel
    intro i j x y hp hx hq hy he
    by_contra hn
    have ht := congrArg (fun a : ℕ => a.testBit y.val) (h i j hn x hp hx)
    change (row x.val).testBit y.val = true at he
    simp [Nat.testBit_and,he,member j y hq hy] at ht
  common := by
    intro i j x hp hi hj ha
    have ht := congrArg (fun a : ℕ => a.testBit x.val)
      (show group i &&& group j = 0 from ha)
    simp [Nat.testBit_and,member i x hp hi,member j x hp hj] at ht

theorem free : Tri L.G := by
  have h : ∀ i j, edge i j → row i.val &&& row j.val = 0 := by decide +kernel
  intro i j k e f g
  have ht := congrArg (fun a : ℕ => a.testBit k.val) (h i j e)
  change (row i.val).testBit k.val = true at f
  change (row j.val).testBit k.val = true at g
  simp [Nat.testBit_and,f,g] at ht

def colour (v : V) : Fin 6 := Fin.ofNat 6 ((0x1c72129229248a2552c461910b288058 >>> (3*v.val)) % 8)

theorem proper : Proper L.G colour := by
  have h : ∀ i j, edge i j → colour i ≠ colour j := by decide +kernel
  exact fun {i j} => h i j

def position (k : ℕ) (b : Bool) : I :=
  Fin.ofNat 4 ((k >>> (if b then 140 else 144)) % 16)

def ok (k : ℕ) (l : Word V) : Bool :=
  l.all fun x => (bits (position k x.1)).testBit x.2.val &&
    l.all fun y => x.1 == y.1 || (row x.2.val).testBit y.2.val

theorem sound {k : ℕ} {l : Word V} (h : ok k l) : L.face l := by
  have hs : ∀ x ∈ l, zone (position k x.1) x.2 ∧
      ∀ y ∈ l, (x.1 == y.1 || (row x.2.val).testBit y.2.val) = true := by
    intro x hx
    have a := List.all_eq_true.mp h x hx
    rw [Bool.and_eq_true,List.all_eq_true] at a
    exact a
  constructor
  · intro x hx y hy hn
    change (row x.2.val).testBit y.2.val = true
    simpa [hn] using (hs _ hx).2 y hy
  · intro b
    refine ⟨position k b,?_⟩
    intro x hx hb
    rw [← hb]
    exact (hs _ hx).1

theorem marked : L.marked = 6 := by decide +kernel

#print axioms free
#print axioms sound
#print axioms proper
end Bounds1013.Parity.U84
