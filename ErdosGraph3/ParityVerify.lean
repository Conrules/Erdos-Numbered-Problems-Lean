import ErdosGraph3.ParityInput
import ErdosGraph3.ParityWire

/-!
# Verifier for the forty-vertex obstruction

Each record encodes a list in its low 42 bits and dictionary
indices above them. Digits 1 to 40 are positive vertices, digits
41 to 80 are negative vertices. Lists are read low digit first.
All entries of an equation are compared with the given dictionary.
-/

namespace Bounds1013.Parity.Input
open Wire

def unpack : ℕ → ℕ → Word V
  | 0, _ => []
  | k+1, a =>
    let d := a % 128
    if d == 0 then []
    else (decide (d ≤ 40), Fin.ofNat 40 (d-1)) :: unpack k (a/128)

def source (x : ℕ) : Word V := unpack 6 x

def checks (w : ℕ → Word V) (x : ℕ) : Bool :=
  ok (source x) && matchesAt w (terms 6 (source x)) (x >>> 42)

def tally : List ℕ → ℕ
  | [] => 0
  | x::l => mask (terms 6 (source x)).length (x >>> 42) ^^^ tally l

def Vanishes (w : ℕ → Word V) (r : ℕ) : Prop :=
  ∀ f, Coherent L.face f → (∀ l, L.face l → 6 ≤ l.length → f l = 0) →
    Wire.eval w f r = 0

variable {w : ℕ → Word V} {r s z : ℕ}

theorem batch {a : List ℕ} (h : a.all (checks w)) (ht : tally a = r) : Vanishes w r := by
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

theorem combine (h : Vanishes w r) (k : Vanishes w s) (he : r ^^^ s = z) :
    Vanishes w z := by
  intro f hf hz
  rw [← he, eval_xor,h f hf hz,k f hf hz,add_zero]

theorem complete (h : Vanishes w 1) (he : w 0 = []) : Height L.face 6 := by
  intro f hf hz
  have hw := eval_unit w f 0 (by decide)
  rw [pow_zero,he] at hw
  exact hw.symm.trans (h f hf hz)

#print axioms batch
#print axioms complete
end Bounds1013.Parity.Input
