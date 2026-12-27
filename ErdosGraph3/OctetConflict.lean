import ErdosGraph3.OctetQuad

/-!
# A finite certificate of incompatible cuts

A mark consists of four byte masks. If at least nine cells are
marked, some column must hit two of them. We test all six pairs
simultaneously. The argument also applies when a subset of the
six cuts has been specified.
-/

namespace Bounds811.Octet
open Finset

def clashes (p q r s : ℕ) :=
  (colA p &&& (colB q ||| colC r ||| colD s)) |||
    (colB q &&& (colC r ||| colD s)) ||| (colC r &&& colD s)

def conflict (w p q r s : ℕ) : Bool :=
  decide (9 ≤ count (side p)+count (side q)+count (side r)+count (side s)) &&
    (w &&& clashes p q r s) == 0

def rejects (w z : ℕ) : Bool :=
  conflict w (z &&& 255) ((z >>> 8) &&& 255) ((z >>> 16) &&& 255) (z >>> 24)

private theorem clash_bits {a b c d : Bool} {A B C D : Bool}
    (h : 2 ≤ a.toNat+b.toNat+c.toNat+d.toNat)
    (h₀ : a → A) (h₁ : b → B) (h₂ : c → C) (h₃ : d → D) :
    (A && (B || C || D) || B && (C || D) || C && D) = true := by
  revert h h₀ h₁ h₂ h₃ a b c d A B C D
  decide +kernel

theorem hit_bit {p q r s : ℕ} {a b c d : I} (h : 2 ≤ hits p q r s a b c d) :
    (clashes p q r s).testBit (pos a b c d) := by
  simp only [clashes,Nat.testBit_or,Nat.testBit_and]
  exact clash_bits h (liftA (s:=p)) (liftB (s:=q)) (liftC (s:=r)) (liftD (s:=s))

variable {V : Type*} [Fintype V] (F : Frame V) {i j k l : I}

def Frame.contains (i j k l : I) (w : ℕ) :=
  ∀ z, w.testBit (pos (F.val i z) (F.val j z) (F.val k z) (F.val l z)) = true

theorem Frame.no_rejection {w : ℕ} (h : F.contains i j k l w) {z : ℕ}
    (he : rejects w z = true) : False := by
  unfold rejects conflict at he
  rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
  obtain ⟨v,hv⟩ := F.collision i j k l he.1
  have h₁ := h v
  have h₂ := hit_bit hv
  have eq := congrArg (fun u : ℕ =>
    u.testBit (pos (F.val i v) (F.val j v) (F.val k v) (F.val l v))) he.2
  simp [Nat.testBit_and,h₁,h₂] at eq

theorem Frame.in_word (h : distinct i j k l) :
    F.contains i j k l (F.face i j k l).word :=
  fun z => (F.fits h z).bit

def prefixWord (a b c : ℕ) :=
  separate &&& agreeWord colA colB a &&& agreeWord colA colC b &&& agreeWord colB colC c

theorem Frame.in_prefix (h : distinct i j k l) :
    F.contains i j k l (prefixWord (F.wall i j) (F.wall i k) (F.wall j k)) := by
  intro z
  have hh := F.in_word h z
  simp only [Quad.word,Nat.testBit_and,Bool.and_eq_true] at hh
  simp only [prefixWord,Nat.testBit_and,Bool.and_eq_true]
  exact hh.1.1.1

#print axioms Frame.no_rejection
#print axioms Frame.in_prefix
end Bounds811.Octet
