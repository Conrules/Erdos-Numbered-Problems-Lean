import ErdosGraph3.ParityLift

/-!
# An input on forty vertices

This is the old part of the 77-vertex graph of Exoo and Goedgebeur.
The five exceptional vertices come first. Their neighbours are
the last fifteen vertices. All data are checked below.
https://arxiv.org/abs/1805.06713
-/

namespace Bounds1013.Parity.Input
open Bounds1011 SimpleGraph Zone
abbrev V := Fin 40

set_option maxHeartbeats 30000000
set_option maxRecDepth 12000

def row (i : ℕ) : ℕ :=
  (0x55287f000128d29f00003498bf00018a471f0000c3255f02820a50b8045004a94500e00898740504052703030803468a010c350283020a5300aa007188815400a2ca00780415248305500a512820180c341880881520d2006022c22440a031884500550c152000a2a28a40001c5424880088f1089000630a43040054405428408a812850806500c12500a30182460018c030982050e24008601a8a1010a064708021408b0c204280a515000700fd0c000000fc54000000fb0a000000f8f0000000faa2000000 >>> (40*i)) % 1099511627776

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

def zone (i : V) : Zone :=
  if i.val < 5 then S else if i.val < 25 then B else A

def L : Frame V where
  G := graph
  tag := zone
  touches := by
    have h : ∀ i j, graph.Adj i j → zone i = S → zone j = A := by decide +kernel
    exact fun {i j} => h i j

theorem free : Tri L.G := by
  have h : ∀ i j, edge i j → row i.val &&& row j.val = 0 := by decide +kernel
  intro i j k e f g
  have ht := congrArg (fun a : ℕ => a.testBit k.val) (h i j e)
  change (row i.val).testBit k.val = true at f
  change (row j.val).testBit k.val = true at g
  simp [Nat.testBit_and,f,g] at ht

def colour (v : V) : Fin 6 := Fin.ofNat 6 ((0x5808024a00a64589b51c2d204c8a2 >>> (3*v.val)) % 8)

theorem proper : Proper L.G colour := by
  have h : ∀ i j, edge i j → colour i ≠ colour j := by decide +kernel
  exact fun {i j} => h i j

def legal (x y : Signed V) : Bool :=
  if x.1 == y.1 then !(x.2.val < 5 && 25 ≤ y.2.val)
  else (row x.2.val).testBit y.2.val

def ok (l : Word V) : Bool := l.all fun x => l.all (legal x)

theorem sound {l : Word V} (h : ok l) : L.face l := by
  have hxy : ∀ x ∈ l, ∀ y ∈ l, legal x y = true :=
    fun x hx => List.all_eq_true.mp (List.all_eq_true.mp h x hx)
  constructor
  · intro x hx y hy hn
    change (row x.2.val).testBit y.2.val = true
    simpa [legal,hn] using hxy x hx y hy
  · intro x hx hs y hy he
    change zone x.2 = S at hs
    change zone y.2 ≠ A
    have ht := hxy x hx y hy
    simp [legal,he] at ht
    intro hy
    unfold zone at hs hy
    split_ifs at hs hy
    omega

#print axioms free
#print axioms sound
end Bounds1013.Parity.Input
