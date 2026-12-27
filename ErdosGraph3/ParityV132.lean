import ErdosGraph3.ParitySeven

/-!
# A cover on 71 vertices

A seven-colour starting graph for a lift to order 132.
The graph is given directly, independently of any previous lift.
All 18 marks belong to disjoint groups.
The nonempty groups, using zero-based vertex indices, are
* {43, 45, 46, 51}
* {16, 34, 65}
* {11, 30, 68}
* {62, 63}
* {24, 69}
* {42, 49}
* {29, 59}

The last zone is central. All the requirements on the zones are
checked against the adjacency rows. Each record has the zone
for its positive side at bit 192 and the negative one at bit 196.
-/

namespace Bounds1013.Parity.V132
open Bounds1011 SimpleGraph
abbrev V := Fin 71
abbrev I := Fin 8

set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

def row (i : ℕ) : ℕ :=
  (0x3fffffc000000000005994bd048400000000fd83ad000400040001e566a400100005000375d0c44000008080055e74b0009400000000677cf0000000105fc00000000000782bf70000000200233017fd00000008403a1093fc0000000052cc081cac000000029062851354000000a56021222358000000b52004a2176000000004013439db4000000320058a0871c000000b4300543036800000110bc142084d0000002a34889040c40000008902260e411c00000190340c1a02d8000004c90161c00790000008232cc2800a60000018290605441a40000030a8d009083a0000000021a9018e6e0000000484038542e20000018086a054414c00000354a080c08358000006b50001a1055000000e05b000a800000079e00000782be0000333c200233017c0023a0088403a10938422820620530202984089a4008106a40e4000093058014b30207000118a100a418a144a00cc2840283c28510004410a452b0109110007402a45a9002510800109a3002009a1ce8214310114803101235018890a050189022c4009d0400101d0a09410810b48e8010a82180002c6919002c504304a062008a1062044000c005a0b4300543000144142110bc14208002908a82a3488904000a926008902260e4001c20c0190340c1a0004096184c90161c0000894c108232cc2800018460218290605440033700030a8d00908021001e7100201e06c0002d206004352031c002807120908070a844008b1482500b1203440486548d1046482101a10830a938081800101a88022540884044030b4043010d40a8802100467140a44606c00d12020d52820302001ba0041ad4000684007c4008390b00050000714008702d80054001e98000e237000400 >>> (71*i)) % 2361183241434822606848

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

def plain (x : V) : Bool := (0x4d37f593fb9efef7ff : ℕ).testBit x.val

def group (i : I) : ℕ :=
  (0x20000000800000000000102000000000020000000000100000001800000000000000040000000010000200010000000200008000000008680000000000 >>> (71*i.val)) % 2361183241434822606848

def bits (i : I) : ℕ :=
  (0x9a6feb27f73dfdeffe24f79247eadb32d18821bfbcb914b6963efed04d080e297d2a7bc03efeb27e73ce06d417409d04ba56bf1aaf678a1880bec619ebf18037fdfb391cacd0c3 >>> (71*i.val)) % 2361183241434822606848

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
  hub := 7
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

def colour (v : V) : Fin 7 := Fin.ofNat 7 ((0x338049236191b26a28c3110112ca10c4a021826b2c180344490b >>> (3*v.val)) % 8)

theorem proper : Proper L.G colour := by
  have h : ∀ i j, edge i j → colour i ≠ colour j := by decide +kernel
  exact fun {i j} => h i j

def position (k : ℕ) (b : Bool) : I :=
  Fin.ofNat 8 ((k >>> (if b then 192 else 196)) % 16)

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

theorem marked : L.marked = 18 := by decide +kernel

#print axioms free
#print axioms sound
#print axioms proper
end Bounds1013.Parity.V132
