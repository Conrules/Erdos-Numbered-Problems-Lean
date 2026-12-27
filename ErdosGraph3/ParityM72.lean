import ErdosGraph3.ParityBoard

/-!
# An input for a lift to 72 vertices

Vertices are numbered from 0. The marked groups are
* {5, 7, 13, 36}
* {0, 2, 8}
* {19, 23, 28}
* {9, 24}
* {6, 26}

The binary rows encode the graph. A separate table tests which
vertices may occur together on the same side of a signed face.
The graph, marking, table and upper colouring are checked here.
-/

namespace Bounds1013.Parity.M72
open Bounds1011 SimpleGraph
abbrev V := Fin 40
abbrev I := Fin 5

set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def row (i : ℕ) : ℕ :=
  (0x3c15f08008cc05f10807421a7205302021840835207200052cc081c01483142090283c28510295808480816a40094c2004013431d14803101230280c4819600407428251d0021504319002c504345083102202d0c01504022178284102a348890404481130720640d03060099202c38808232cc2880c148302a20c2a34024a0200403c058004352031c048403854209402c480d1a208c90c2a9380818002048034208c043502a20281488c058d528203020d6a00034a0e42c001400e05b000a00e237000400 >>> (40*i)) % 1099511627776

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

def mark (x : V) : Option I :=
  let k := (0x1000000030504300030000010004215100202 >>> (4*x.val)) % 16
  if k = 0 then none else some (Fin.ofNat 5 (k-1))

def bits (i : I) : ℕ :=
  (0x2fac03d45ae4cb530e18aa72ccd81800c077c11fd7a0743ca2 >>> (40*i.val)) % 1099511627776

def remote (i : I) (x : V) : Prop := (bits i).testBit x.val = true

instance (i : I) : DecidablePred (remote i) :=
  fun x => inferInstanceAs (Decidable ((bits i).testBit x.val = true))

def L : Pattern I V where
  G := graph
  mark := mark
  far := remote
  member := by
    have h : ∀ i x, mark x = some i → remote i x := by decide +kernel
    exact fun {i x} => h i x
  unique := by
    have h : ∀ i j x, remote i x → mark x = some j → i = j := by decide +kernel
    exact fun {i j x} => h i j x
  separate := by
    have h : ∀ i x y, mark x = some i → edge x y → ¬remote i y := by decide +kernel
    exact fun {i x y} => h i x y

theorem free : Tri L.G := by
  have h : ∀ i j, edge i j → row i.val &&& row j.val = 0 := by decide +kernel
  intro i j k e f g
  have ht := congrArg (fun a : ℕ => a.testBit k.val) (h i j e)
  change (row i.val).testBit k.val = true at f
  change (row j.val).testBit k.val = true at g
  simp [Nat.testBit_and,f,g] at ht

def colour (v : V) : Fin 6 := Fin.ofNat 6 ((0x64209345b209b216c801368a408114 >>> (3*v.val)) % 8)

theorem proper : Proper L.G colour := by
  have h : ∀ i j, edge i j → colour i ≠ colour j := by decide +kernel
  exact fun {i j} => h i j

def allow (i : ℕ) : ℕ :=
  (0xffffffffffffffffffffffffffffffd7a0743ca2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaa72ccd818ffffffffff2fac03d45affffffffffe4cb530e18aa72ccd818ffffffffffffffffffffffffffffffaa72ccd818ffffffffffffffffffffffffffffffffffffffffffffffffffd7a0743ca2ffffffffffffffffffffffffffffffe4cb530e1800c077c11fd7a0743ca22fac03d45ad7a0743ca2ffffffffffffffffffff00c077c11fffffffffff00c077c11f >>> (40*i)) % 1099511627776

theorem permits : ∀ i (x y : V), mark x = some i →
    (allow x.val).testBit y.val → remote i y := by decide +kernel

def legal (x y : Signed V) : Bool :=
  if x.1 == y.1 then (allow x.2.val).testBit y.2.val
  else (row x.2.val).testBit y.2.val

def ok (l : Word V) : Bool := l.all fun x => l.all (legal x)

theorem sound {l : Word V} (h : ok l) : L.face l := by
  have hxy : ∀ x ∈ l, ∀ y ∈ l, legal x y = true :=
    fun x hx => List.all_eq_true.mp (List.all_eq_true.mp h x hx)
  constructor
  · intro x hx y hy hn
    change (row x.2.val).testBit y.2.val = true
    simpa [legal,hn] using hxy x hx y hy
  · intro x hx i hs y hy he
    exact permits i x.2 y.2 hs (by simpa [legal,he] using hxy x hx y hy)

theorem marked : L.marked = 14 := by decide +kernel

#print axioms free
#print axioms sound
end Bounds1013.Parity.M72
