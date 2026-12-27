import ErdosGraph3.OctetCode

/-!
# Computing the sorted representatives one cut at a time

At adjacent colour positions, until the first differing bit, the
next bit cannot rise. The mask u remembers which positions have
already differed. Thus each new mask can be filtered immediately.
-/

namespace Bounds811.Octet
open Finset

def Sorted (q : Quad) : Prop :=
  step (0) q.a ∧
  step (diff q.a) q.b ∧
  step (diff q.a ||| diff q.b) q.c ∧
  step (diff q.a ||| diff q.b ||| diff q.c) q.d ∧
  step (diff q.a ||| diff q.b ||| diff q.c ||| diff q.d) q.e ∧
  step (diff q.a ||| diff q.b ||| diff q.c ||| diff q.d ||| diff q.e) q.f

private theorem bit_order (a b c d e f a₁ b₁ c₁ d₁ e₁ f₁ : Bool)
    (h : 32*a₁.toNat+16*b₁.toNat+8*c₁.toNat+4*d₁.toNat+2*e₁.toNat+1*f₁.toNat ≤
      32*a.toNat+16*b.toNat+8*c.toNat+4*d.toNat+2*e.toNat+1*f.toNat) :
    (a₁ → a) ∧
    (a = a₁ → b₁ → b) ∧
    (a = a₁ → b = b₁ → c₁ → c) ∧
    (a = a₁ → b = b₁ → c = c₁ → d₁ → d) ∧
    (a = a₁ → b = b₁ → c = c₁ → d = d₁ → e₁ → e) ∧
    (a = a₁ → b = b₁ → c = c₁ → d = d₁ → e = e₁ → f₁ → f) := by
  revert h a b c d e f a₁ b₁ c₁ d₁ e₁ f₁
  decide +kernel

private theorem xor_zero (x y : Bool) : (x ^^ y) = false ↔ x = y := by
  cases x <;> cases y <;> decide

theorem sorted_of {q : Quad} (h : Antitone q.sig) : Sorted q := by
  have bits (i : ℕ) (hi : i < 7) :=
    bit_order (q.a.testBit i) (q.b.testBit i) (q.c.testBit i) (q.d.testBit i) (q.e.testBit i) (q.f.testBit i)
      (q.a.testBit (i+1)) (q.b.testBit (i+1)) (q.c.testBit (i+1)) (q.d.testBit (i+1)) (q.e.testBit (i+1)) (q.f.testBit (i+1)) (by
        have ht := h (a := ⟨i,by omega⟩) (b := ⟨i+1,by omega⟩) (by simp)
        simp only [Quad.sig,sig3,side] at ht
        omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply step_of
    intro i hi hu hv
    have hh := (bits i hi).1
    exact hh hv
  · apply step_of
    intro i hi hu hv
    simp only [diff,Nat.testBit_xor,add_comm 1 i,Nat.testBit_shiftRight,xor_zero] at hu
    have hh := (bits i hi).2.1
    exact hh hu hv
  · apply step_of
    intro i hi hu hv
    simp only [diff,Nat.testBit_or,Nat.testBit_xor,add_comm 1 i,Nat.testBit_shiftRight,Bool.or_eq_false_iff,xor_zero] at hu
    have hh := (bits i hi).2.2.1
    exact hh hu.1 hu.2 hv
  · apply step_of
    intro i hi hu hv
    simp only [diff,Nat.testBit_or,Nat.testBit_xor,add_comm 1 i,Nat.testBit_shiftRight,Bool.or_eq_false_iff,xor_zero] at hu
    have hh := (bits i hi).2.2.2.1
    exact hh hu.1.1 hu.1.2 hu.2 hv
  · apply step_of
    intro i hi hu hv
    simp only [diff,Nat.testBit_or,Nat.testBit_xor,add_comm 1 i,Nat.testBit_shiftRight,Bool.or_eq_false_iff,xor_zero] at hu
    have hh := (bits i hi).2.2.2.2.1
    exact hh hu.1.1.1 hu.1.1.2 hu.1.2 hu.2 hv
  · apply step_of
    intro i hi hu hv
    simp only [diff,Nat.testBit_or,Nat.testBit_xor,add_comm 1 i,Nat.testBit_shiftRight,Bool.or_eq_false_iff,xor_zero] at hu
    have hh := (bits i hi).2.2.2.2.2
    exact hh hu.1.1.1.1 hu.1.1.1.2 hu.1.1.2 hu.1.2 hu.2 hv

#print axioms sorted_of
end Bounds811.Octet
