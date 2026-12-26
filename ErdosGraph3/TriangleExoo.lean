import ErdosGraph3.TriangleSignalData
import ErdosGraph3.TriangleSeed

/-!
# Exoo and Goedgebeur's order-77 graph

We follow the numbering in the Appendix of their paper.
https://arxiv.org/abs/1805.06713

The original vertices are 0 through 39. The five exceptional
vertices are 0 through 4. For 5 ≤ i < 40 vertex i+35 is a
shadow of i. The two added vertices are 75 and 76. We will
use the fact that 70 sees all five exceptional vertices.
-/

namespace Bounds1013.Example
open Bounds1011 SimpleGraph Check

set_option maxHeartbeats 60000000
set_option maxRecDepth 12000

abbrev V := Fin 77

def line (i : ℕ) : ℕ := (0x7ffffffff000000000000007ffff800000000fc000000000000154a1fe000000000000251a53f00000000000003498bf8000000000000c5238fc00000000000030c957e000000000050414a171000000000045004a9458000000000070044c3a40000000001410149c0e0000000000610068d15000000000010c3502838000000000105298055400000000001c622055200000000001459400f10000000000415248305c00000000280528941060000000006030d06203000000001102a41a4018000000006022c22440c000000005018c422806000000001543054800300000000145451480018000000001c54248800c00000000447884480060000000018c290c1003000000000a880a850818000000008a81285080c00000000328060928060000000028c06091803000000000318061304180000000050e2400860c000000000d45080850600000000191c20085030000000011618408501800000000a5150007000000154a180002a943f8000251a500004a34a7c00003498a000069317e0000c523800018a471f000030c9500006192af8050414a140a082942e0045004a9408a009528a0070044c300e008987401410149c028202938180610068d00c200d1a28010c3502802186a0506010529805020a5300aa001c622050038c440aa001459400c028b2801e0041524830082a49060a280528941500a51282006030d0620c061a0c401102a41a4220548348006022c2244c0458448805018c4228a0318845001543054802a860a900014545148028a8a2900001c542488038a849100044788448088f108900018c290c1031852182000a880a8509510150a1008a8128509150250a1003280609286500c1250028c0609185180c1230003180613046300c2608050e240086a1c48010c00d45080851a8a1010a0191c2008532384010a011618408522c30810a00a515000714a2a000e00fe8600000fd0c0000007f15000007e2a0000003f61400003ec28000001f8f000001f1e0000000fd5100000faa2000000 >>> (77*i)) &&& 151115727451828646838271

def link (i j : V) : Prop := (line i.val).testBit j.val = true
instance linkDec : DecidableRel link :=
  fun i j => inferInstanceAs (Decidable ((line i.val).testBit j.val = true))

def G : SimpleGraph V where
  Adj := link
  symm := by
    have h : ∀ i j : V, link i j → link j i := by decide +kernel
    exact ⟨h⟩
  loopless := ⟨by
    have h : ∀ i : V, ¬ link i i := by decide +kernel
    exact h⟩

instance : DecidableRel G.Adj := linkDec

theorem pairs : darts G = 1290 := by decide +kernel

theorem free : Tri G := by
  have h : ∀ i j : V, link i j → line i.val &&& line j.val = 0 := by decide +kernel
  intro i j k e f g
  have ht := congrArg (fun a : ℕ => a.testBit k.val) (h i j e)
  change (line i.val).testBit k.val = true at f
  change (line j.val).testBit k.val = true at g
  simp [Nat.testBit_and, f, g] at ht

def old (i : ℕ) : V := Fin.ofNat 77 i
def copy (i : ℕ) : V := Fin.ofNat 77 (i+35)

theorem old_edges (i j : ℕ) (hi : 5 ≤ i) (hi' : i < 40) (hj : 5 ≤ j) (hj' : j < 40)
    (h : (row i).testBit j) :
    G.Adj (old i) (old j) ∧ G.Adj (old i) (copy j) ∧ G.Adj (copy i) (old j) := by
  have c : ∀ x y : Fin 40, 5 ≤ x.val → 5 ≤ y.val → (row x.val).testBit y.val →
      G.Adj (old x.val) (old y.val) ∧ G.Adj (old x.val) (copy y.val) ∧
      G.Adj (copy x.val) (old y.val) := by decide +kernel
  exact c ⟨i,hi'⟩ ⟨j,hj'⟩ hi hj h

theorem copy_beta (i : ℕ) (hl : 5 ≤ i) (hu : i < 40) : G.Adj (copy i) 76 := by
  have c : ∀ x : Fin 40, 5 ≤ x.val → G.Adj (copy x.val) 76 := by decide +kernel
  exact c ⟨i,hu⟩ hl

theorem copy_alpha : ∀ j : Fin 20, G.Adj (copy (5+j.val)) 75 := by decide +kernel
theorem common : ∀ s : Fin 5, G.Adj (old s.val) 70 := by decide +kernel
theorem exceptional : ∀ s : Fin 5, G.Adj (old s.val) 75 := by decide +kernel
theorem distinct : G.Adj 70 76 := by decide +kernel

theorem gate (s : Fin 5) (j : Fin 20) (i : ℕ) (hi : i < 40)
    (h : (row i).testBit (40 + (20*s.val + j.val))) :
    G.Adj (old s.val) (old i) ∧ G.Adj (old s.val) (copy i) := by
  have c : ∀ s : Fin 5, ∀ j : Fin 20, ∀ x : Fin 40,
      (row x.val).testBit (40 + (20*s.val + j.val)) →
      G.Adj (old s.val) (old x.val) ∧ G.Adj (old s.val) (copy x.val) := by decide +kernel
  exact c s j ⟨i,hi⟩ h

theorem relay (s : Fin 5) (j : Fin 20) (i : ℕ) (hi : i < 40)
    (h : (row i).testBit (140 + (20*s.val + j.val))) :
    G.Adj (old s.val) (old i) ∧ G.Adj (copy (5+j.val)) (old i) := by
  have c : ∀ s : Fin 5, ∀ j : Fin 20, ∀ x : Fin 40,
      (row x.val).testBit (140 + (20*s.val + j.val)) →
      G.Adj (old s.val) (old x.val) ∧ G.Adj (copy (5+j.val)) (old x.val) := by decide +kernel
  exact c s j ⟨i,hi⟩ h

#print axioms free
#print axioms relay
end Bounds1013.Example
