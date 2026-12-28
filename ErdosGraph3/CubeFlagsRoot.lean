import ErdosGraph3.CubeFlagsForms
import ErdosGraph3.CubeDenseCount

/-!
# Applying the three-cube test to a rooted word

Use all ordered triples of directions, including repetitions.
Blindness and commutation identify the four terms of a sector
with the same rooted test at four translates of a word.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Flags

variable {V : Type*} [LinearOrder V] {f : Rules V}
  {i j k : V} {x : Finset V} {T : Test} {L A B C : ℕ} {l : Factors}

def bit (f : Rules V) (i : V) (x : Finset V) := decide (f i x = 1)

def bill (T : Test) (f : Rules V) (i j k : V) (x : Finset V) : ℝ :=
  T (bit f i x) (bit f j x) (bit f j (toggle i x)) (bit f i (toggle j x))
    (bit f k x) (bit f k (toggle i x)) (bit f i (toggle k x))

def panel (T : Test) (f : Rules V) (i j k : V) (x : Finset V) : ℝ :=
  sector T
    (bit f i x) (bit f i (toggle j x)) (bit f i (toggle k x)) (bit f i (toggle k (toggle j x)))
    (bit f j x) (bit f j (toggle k x)) (bit f j (toggle i x)) (bit f j (toggle i (toggle k x)))
    (bit f k x) (bit f k (toggle i x)) (bit f k (toggle j x)) (bit f k (toggle j (toggle i x)))

theorem around (v : Valid T L) (f : Rules V) (i j k : V) (x : Finset V) :
    12 * (L:ℝ) ≤ panel T f i j k x + panel T f j k i x + panel T f k i j x := by
  unfold panel
  norm_cast
  exact v _ _ _ _ _ _ _ _ _ _ _ _

theorem cancel_mid (i j : V) (x : Finset V) :
    toggle i (toggle j (toggle i x)) = toggle j x := by rw [toggle_comm i j,toggle_twice]

variable [Fintype V]

theorem drop_bit (h : Blind univ f) (i : V) (x : Finset V) :
    bit f i (toggle i x) = bit f i x := by rw [bit,h.toggle (mem_univ _),bit]

theorem drop_mid (h : Blind univ f) (i j : V) (x : Finset V) :
    bit f i (toggle j (toggle i x)) = bit f i (toggle j x) := by
  rw [toggle_comm,drop_bit h]

theorem drop_end (h : Blind univ f) (i j k : V) (x : Finset V) :
    bit f i (toggle j (toggle k (toggle i x))) = bit f i (toggle j (toggle k x)) := by
  rw [toggle_comm k i,drop_mid h]

theorem panel_eq (h : Blind univ f) (T : Test) (i j k : V) (x : Finset V) :
    panel T f i j k x = bill T f i j k x + bill T f i j k (toggle j x) +
      bill T f i j k (toggle k x) + bill T f i j k (toggle k (toggle j x)) := by
  simp only [panel,sector,bill,Nat.cast_add,toggle_twice,cancel_mid,drop_bit h,drop_mid h,drop_end h]
  simp only [toggle_comm]

def charge (T : Test) (f : Rules V) (i j k : V) :=
  (uniform V).E (bill T f i j k)

theorem panel_mean (h : Blind univ f) (T : Test) (i j k : V) :
    (uniform V).E (panel T f i j k) = 4 * charge T f i j k := by
  have e : panel T f i j k = (fun x => bill T f i j k x + bill T f i j k (toggle j x) +
      bill T f i j k (toggle k x) + bill T f i j k (toggle k (toggle j x))) :=
    funext (panel_eq h T i j k)
  rw [e,(uniform _).add,(uniform _).add,(uniform _).add,mean_toggle j (bill T f i j k),
    mean_toggle k (bill T f i j k),mean_toggle j (fun x => bill T f i j k (toggle k x)),
    mean_toggle k (bill T f i j k),charge]
  ring

end Flags

#print axioms Flags.around
#print axioms Flags.panel_eq
#print axioms Flags.panel_mean
end Bounds86
