import ErdosGraph3.ParityWire

/-!
# Sixteen-bit indices for larger parity certificates

This version of the dictionary admits up to 65536 distinct words.
Only used entries contribute to the sum. The proof of a matched
record still uses Wire.sum_terms.
-/

namespace Bounds1013.Parity.Wide
open Finset

variable {X : Type}

/-- Sum the values in the positions of a mask. -/
def eval (w : ℕ → X) (f : X → Bit) (m : ℕ) : Bit :=
  ∑ i ∈ range 65536, if m.testBit i then f (w i) else 0

variable (w : ℕ → X) (f : X → Bit)

@[simp] theorem eval_zero : eval w f 0 = 0 := by simp [eval]

theorem eval_xor (a b : ℕ) :
    eval w f (a ^^^ b) = eval w f a + eval w f b := by
  unfold eval
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp

theorem eval_unit (i : ℕ) (hi : i < 65536) : eval w f (2^i) = f (w i) := by
  unfold eval
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp
  · intro j _ hne
    simp [Nat.testBit_two_pow_of_ne, Ne.symm hne]

def mask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => (2^(a%65536)) ^^^ mask n (a/65536)

def matchesAt [BEq X] (w : ℕ → X) : List X → ℕ → Bool
  | [], _ => true
  | x::l, a => x == w (a%65536) && matchesAt w l (a/65536)

theorem eval_mask [BEq X] [LawfulBEq X] {l : List X} {a : ℕ}
    (h : matchesAt w l a) : eval w f (mask l.length a) = (l.map f).sum := by
  induction l generalizing a with
  | nil => simp [mask]
  | cons x l ih =>
    simp only [matchesAt,Bool.and_eq_true,beq_iff_eq] at h
    rw [List.length_cons,mask,eval_xor,eval_unit _ _ _ (by omega),ih h.2]
    simp [h.1]

#print axioms eval_mask
#print axioms eval_xor
end Bounds1013.Parity.Wide
