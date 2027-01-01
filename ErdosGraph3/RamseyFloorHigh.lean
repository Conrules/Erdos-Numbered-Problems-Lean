import ErdosGraph3.RamseyFloorOpposite

/-!
# An additive size threshold for every uniformity at least eight

Write r for the input uniformity. For the (+1,+2) step the first
input size can be as small as r+2. The second can be r+3, or r+2
for odd r. The proof uses the same rule throughout this range.
-/

noncomputable section
namespace Bounds562.Step.Low
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {c : Finset (Fin n) → Bool}

theorem first (h : 8 ≤ r) : Cert (by_shape rule) r (r+3) 1 true := by
  intro t l i
  exact incompatible (blue (by omega) (by omega) i)

theorem second (h : 8 ≤ r) (a : r+4 ≤ m) (q : r+5 ≤ m ∨ r%2 = 1) :
    Cert (by_shape rule) r m 2 false := by
  intro t l i
  exact incompatible (red (by omega) (by omega) (by omega) i)

theorem large (h : 8 ≤ r) (x : r+2 ≤ k) (y : r+2 ≤ m) (z : r+3 ≤ m ∨ r%2 = 1)
    (i : Avoid c r k true) (j : Avoid c r m false) :
    Avoid (route (by_shape rule) c) (r+1) (k+1) true ∧
    Avoid (route (by_shape rule) c) (r+1) (m+2) false :=
  ⟨(first h).step (free _) (by omega) (by omega) i,
    (second h (by omega : r+4 ≤ m+2) (by omega)).step (free _) (by omega) le_rfl j⟩

theorem big_step (h : 8 ≤ r) (x : r+2 ≤ k) (y : r+2 ≤ m) (z : r+3 ≤ m ∨ r%2 = 1)
    (g : Off (Fin n) r k m) : Off (Word n) (r+1) (k+1) (m+2) := by
  obtain ⟨c,i,j⟩ := g
  exact ⟨_,large h x y z i j⟩

theorem big_bound (h : 8 ≤ r) (x : r+2 ≤ k) (y : r+2 ≤ m) (z : r+3 ≤ m ∨ r%2 = 1) :
    2^(Ramsey r k m - 1) < Ramsey (r+1) (k+1) (m+2) := by
  have g := predecessor (by omega : 0 < k) (by omega : 0 < m) r
  exact threshold.mp (big_step h x y z g).power

#print axioms first
#print axioms second
#print axioms large
#print axioms big_bound
end Bounds562.Step.Low
