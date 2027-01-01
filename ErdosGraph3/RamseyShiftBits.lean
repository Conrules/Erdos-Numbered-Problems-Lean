import ErdosGraph3.RamseyShapeTwo

/-!
# Prefix coding and asymmetric increments

Record internal vertices with a one and leaves with a zero,
reading the tree in preorder from the least significant bit.
The root is internal on every relevant shape. The remaining bits
index the table for the non-caterpillar colours.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r : ℕ} {i j : Fin n} {x y z : Word n}
  {S T L A B U W : Finset (Word n)} {D E : Finset (Fin n)}
  {p q t u v w : Shape}

variable {C V : Type} {c : Finset (Fin n) → C} {z₀ : C} {F : Shape → Option C}

variable {d : Finset V → Bool} {a : Bool} {h : Finset (Fin n) → Bool}

def pre : Shape → ℕ
  | tip => 0
  | join p q => 1 + 2*pre p + 2^(2*mass p)*pre q

def lookup (w : ℕ) (t : Shape) := w.testBit (pre t / 2)

theorem asymmetric_transfer {f : Shape → Bool} (i : 3 ≤ r)
    (p : check f r (r+2) 1 true) (q : check f r (r+3) 2 false)
    (x : r+1 ≤ k) (y : r+1 ≤ m) (g : Off (Fin n) r k m) :
    Off (Word n) (r+1) (k+1) (m+2) := by
  obtain ⟨h,a,b⟩ := g
  exact ⟨route (by_shape f) h,
    (certificate (by omega) p).step (free _) (by omega) (by omega) a,
    (certificate (by omega) q).step (free _) (by omega) (by omega) b⟩

theorem shifted {f : Shape → Bool} (i : 3 ≤ r)
    (p : check f r (r+2) 1 true) (q : check f r (r+3) 2 false)
    (x : r+1 ≤ k) (y : r+1 ≤ m) :
    2^(Ramsey r k m - 1) < Ramsey (r+1) (k+1) (m+2) := by
  have h := predecessor (by omega : 0 < k) (by omega : 0 < m) r
  exact threshold.mp (asymmetric_transfer i p q x y h).power

#print axioms asymmetric_transfer
#print axioms shifted
end Bounds562.Step
