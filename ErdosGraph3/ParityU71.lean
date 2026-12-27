import ErdosGraph3.ParityRegister

/-!
# A cover on 40 vertices

The fourth and fifth groups share vertex 13. Their union is independent.
The sixteen distinct marks and seven zones give a saving of nine.
The nonempty groups, using zero-based vertex indices, are
* {0, 2, 20}
* {19, 23, 28}
* {7, 31, 36}
* {13, 17, 24}
* {6, 13, 26}
* {27, 32}

The last zone is central. All the requirements on the zones are
checked against the adjacency rows. Each record has the zone
for its positive side at bit 140 and the negative one at bit 144.
-/

namespace Bounds1013.Parity.U71
open Bounds1011 SimpleGraph
abbrev V := Fin 40
abbrev I := Fin 7

set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def row (i : ℕ) : ℕ :=
  (0x3e15f08008cc05f10807401a7205302221840835207200052cc081c01483142090283c28510295808480816a40094c2004013431d14803101230280c4819600407408251d0021504319002c500345083102202d0c017040221782a4102a3488b0404481130720640d03260099202c18808232cc0880c148300a20c2a34004a090007408a0004352031c048403a54209402c480d1a208c90c2a9380818002048036208c042500a20281488e058d528201020d6a00014a0e42c001400e05b000a00e237000400 >>> (40*i)) % 1099511627776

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

def plain (x : V) : Bool := (0xee6265df3a : ℕ).testBit x.val

def group (i : I) : ℕ :=
  (0x10800000000040020400001022000108000008000108800000000100005 >>> (40*i.val)) % 1099511627776

def bits (i : I) : ℕ :=
  (0xee6265df3aed68215a282e2401f55a664303a718d6a06495a2aa72ccd8180040754b3f >>> (40*i.val)) % 1099511627776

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
  hub := 6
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

def colour (v : V) : Fin 6 := Fin.ofNat 6 ((0x48a29041525b8c081984a09b443220 >>> (3*v.val)) % 8)

theorem proper : Proper L.G colour := by
  have h : ∀ i j, edge i j → colour i ≠ colour j := by decide +kernel
  exact fun {i j} => h i j

def position (k : ℕ) (b : Bool) : I :=
  Fin.ofNat 7 ((k >>> (if b then 140 else 144)) % 16)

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

theorem marked : L.marked = 16 := by decide +kernel

#print axioms free
#print axioms sound
#print axioms proper
end Bounds1013.Parity.U71
