import ErdosGraph3.ParityVerify
import ErdosGraph3.ParityMarked

/-!
# Reusing the signed-list certificate with an arbitrary marking

The graph and the same-side permissions both enter the local
test. The bit dictionary and incidence equations use the same
format as in ParityVerify.
-/

namespace Bounds1013.Parity.Board
open Wire
abbrev V := Input.V
variable {I : Type}

def checks (ok : Word V → Bool) (w : ℕ → Word V) (x : ℕ) : Bool :=
  ok (Input.source x) && matchesAt w (terms 6 (Input.source x)) (x >>> 42)

def Vanishes (L : Pattern I V) (w : ℕ → Word V) (r : ℕ) : Prop :=
  ∀ f, Coherent L.face f → (∀ l, L.face l → 6 ≤ l.length → f l = 0) →
    Wire.eval w f r = 0

variable {L : Pattern I V} {w : ℕ → Word V} {r s z : ℕ}

theorem batch {ok : Word V → Bool} (sound : ∀ {l}, ok l → L.face l)
    {a : List ℕ} (h : a.all (checks ok w)) (ht : Input.tally a = r) :
    Vanishes L w r := by
  subst r
  intro f hf hz
  induction a with
  | nil => simp [Input.tally]
  | cons x a ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have hr := h.1
    rw [checks,Bool.and_eq_true] at hr
    have hl := sound hr.1
    rw [Input.tally,eval_xor,ih h.2,add_zero,eval_mask _ _ hr.2]
    exact sum_terms 6 hf hz hl (L.reflect _ hl)

theorem combine (h : Vanishes L w r) (k : Vanishes L w s) (he : r ^^^ s = z) :
    Vanishes L w z := by
  intro f hf hz
  rw [← he, eval_xor,h f hf hz,k f hf hz,add_zero]

theorem complete (h : Vanishes L w 1) (he : w 0 = []) : Height L.face 6 := by
  intro f hf hz
  have hw := eval_unit w f 0 (by decide)
  rw [pow_zero,he] at hw
  exact hw.symm.trans (h f hf hz)

#print axioms batch
#print axioms complete
end Bounds1013.Parity.Board
