import ErdosGraph3.ParityCovered
import ErdosGraph3.ParityWire

/-!
# Obstruction certificates with two explicit zone indices

Each record supplies one allowed zone for each side of its word.
The validator checks every membership and cross edge. For a word
of length at most six the low 42 bits encode the signed vertices,
the next bits encode the indices of the terms of the equation.
The zone checks can use the higher bits. The arithmetic proof only
uses the results of the checks and never assumes a bit layout.
-/

namespace Bounds1013.Parity.Register
open Wire
variable {n : ℕ} [NeZero n] {I : Type}

def unpack (n : ℕ) [NeZero n] : ℕ → ℕ → Word (Fin n)
  | 0, _ => []
  | k+1, a =>
    let d := a % 128
    if d == 0 then []
    else (decide (d ≤ n), Fin.ofNat n (d-1)) :: unpack n k (a/128)

def source (n : ℕ) [NeZero n] (x : ℕ) : Word (Fin n) := unpack n 6 x

def checks (ok : ℕ → Word (Fin n) → Bool) (w : ℕ → Word (Fin n)) (x : ℕ) : Bool :=
  ok x (source n x) && matchesAt w (terms 6 (source n x)) (x >>> 42)

def tally (n : ℕ) [NeZero n] : List ℕ → ℕ
  | [] => 0
  | x::l => mask (terms 6 (source n x)).length (x >>> 42) ^^^ tally n l

def Vanishes (L : Cover I (Fin n)) (w : ℕ → Word (Fin n)) (r : ℕ) : Prop :=
  ∀ f, Coherent L.face f → (∀ l, L.face l → 6 ≤ l.length → f l = 0) →
    Wire.eval w f r = 0

variable {L : Cover I (Fin n)} {w : ℕ → Word (Fin n)} {r s z : ℕ}

theorem batch {ok : ℕ → Word (Fin n) → Bool} (sound : ∀ {x l}, ok x l → L.face l)
    {a : List ℕ} (h : a.all (checks ok w)) (ht : tally n a = r) :
    Vanishes L w r := by
  subst r
  intro f hf hz
  induction a with
  | nil => simp [tally]
  | cons x a ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have hr := h.1
    rw [checks,Bool.and_eq_true] at hr
    have hl := sound hr.1
    rw [tally,eval_xor,ih h.2,add_zero,eval_mask _ _ hr.2]
    exact sum_terms 6 hf hz hl (L.reflect _ hl)

omit [NeZero n] in
theorem combine (h : Vanishes L w r) (k : Vanishes L w s) (he : r ^^^ s = z) :
    Vanishes L w z := by
  intro f hf hz
  rw [← he, eval_xor,h f hf hz,k f hf hz,add_zero]

omit [NeZero n] in
theorem complete (h : Vanishes L w 1) (he : w 0 = []) : Height L.face 6 := by
  intro f hf hz
  have hw := eval_unit w f 0 (by decide)
  rw [pow_zero,he] at hw
  exact hw.symm.trans (h f hf hz)

#print axioms batch
#print axioms complete
end Bounds1013.Parity.Register
