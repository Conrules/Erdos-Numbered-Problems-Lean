import ErdosGraph3.BicliqueMatrixTotal

/-!
# A finite two-colour rectangle bound

No square-shape hypothesis is needed here. The two sides have
sizes a+2 and n, and the host has 2k rows.
-/

noncomputable section
namespace Bounds560.Matrix
open Finset Real Bounds560.Rows
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y T : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {t u r z : ℝ} {a b m n k : ℕ}

def denom (k a : ℕ) : ℝ := 2*(k:ℝ)-3*a-4

def budget (k a : ℕ) (r : ℝ) := (2*(k:ℝ)-a)*level r + 3*r^9

theorem two_colours (hr : 8 ≤ r) (nr : (n:ℝ) ≤ r^4) (e : #X = 2*k)
    (d : 0 ≤ denom k a)
    (h : ¬rectangle A X Y (a+2) n) (f : ¬rectangle (flip A) X Y (a+2) n) :
    (#Y:ℝ) * (k.choose a:ℝ) * denom k a ≤
      4 * ((2*k).choose a:ℝ) * budget k a r := by
  have j : 4*((k:ℝ)-a-slope #X a) = denom k a := by
    unfold slope denom
    rw [e]
    push_cast
    ring
  have l := (together_total A Y e (by linarith only [j,d] :
    0 ≤ (k:ℝ)-a-slope #X a)).trans (add_le_add (total hr nr h) (total hr nr f))
  unfold term at l
  rw [e] at l j
  unfold budget
  push_cast at l
  rw [←j]
  linarith only [l]
#print axioms two_colours
end Bounds560.Matrix
