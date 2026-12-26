import ErdosGraph3.ParityCochain
import Mathlib.Data.Nat.Bitwise

/-!
# Checking a sum of parity identities

Each bit in the accumulator denotes one entry of an arbitrary
dictionary. An occurrence is counted only after matching its value
against that entry. Thus neither uniqueness nor completeness of
the dictionary is assumed.
-/

namespace Bounds1013.Parity.Wire
open Finset

variable {X : Type}

/-- Sum the values in the positions of a mask. -/
def eval (w : ℕ → X) (f : X → Bit) (m : ℕ) : Bit :=
  ∑ i ∈ range 8192, if m.testBit i then f (w i) else 0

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

theorem eval_unit (i : ℕ) (hi : i < 8192) : eval w f (2^i) = f (w i) := by
  unfold eval
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp
  · intro j _ hne
    simp [Nat.testBit_two_pow_of_ne, Ne.symm hne]

def mask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => (2^(a%8192)) ^^^ mask n (a/8192)

def matchesAt [BEq X] (w : ℕ → X) : List X → ℕ → Bool
  | [], _ => true
  | x::l, a => x == w (a%8192) && matchesAt w l (a/8192)

theorem eval_mask [BEq X] [LawfulBEq X] {l : List X} {a : ℕ}
    (h : matchesAt w l a) : eval w f (mask l.length a) = (l.map f).sum := by
  induction l generalizing a with
  | nil => simp [mask]
  | cons x l ih =>
    simp only [matchesAt,Bool.and_eq_true,beq_iff_eq] at h
    rw [List.length_cons,mask,eval_xor,eval_unit _ _ _ (by omega),ih h.2]
    simp [h.1]

def deletes : List X → List (List X)
  | [] => []
  | x::t => t :: (deletes t).map (List.cons x)

theorem sum_deletes (g : Co X) (l : List X) : ((deletes l).map g).sum = D g l := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    rw [deletes,List.map_cons,List.sum_cons,List.map_map,D_cons]
    exact congrArg (g l + ·) (ih (g ∘ List.cons x))

variable {V : Type} (n : ℕ)

def terms (l : Word V) : List (Word V) :=
  if n ≤ l.length then deletes l else l :: turn l :: deletes l

theorem sum_terms {P : Word V → Prop} {g : Co (Signed V)}
    (h : Coherent P g) (hz : ∀ l, P l → n ≤ l.length → g l = 0)
    {l : Word V} (hl : P l) (ht : P (turn l)) :
    ((terms n l).map g).sum = 0 := by
  unfold terms
  split
  next he =>
    rw [sum_deletes,h l hl,hz _ hl he,hz _ ht (by simpa using he),add_zero]
  next =>
    simp only [List.map_cons,List.sum_cons,sum_deletes,h l hl]
    rw [add_comm (g l) (g (turn l)),cancel,twice]

#print axioms eval_mask
#print axioms sum_terms
end Bounds1013.Parity.Wire
