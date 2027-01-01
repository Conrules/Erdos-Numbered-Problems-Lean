import ErdosGraph3.RamseyShiftBits

/-!
# Small uniformities in the constant-threshold step

These two finite tables recover the needed five-to-six and
six-to-seven asymmetric steps from Lysenstøen, arXiv:2612.00040,
Section 5. They work with initial sizes (8,5) and (8,7)
respectively. At six the rule here is distinct from the
symmetric (+2,+2) construction.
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

def small5 := lookup 0x280208000000000028000000000000000000000000

def small6 := lookup
  0x68042028800000024000406880044840804000000000000000000000000000006004202880000000680008000006480880088080000000006800080000000800806880800000080080000000000000000000000000

set_option maxHeartbeats 6200000
theorem test5a : check small5 5 9 1 true = true := by decide +kernel
theorem test5b : check small5 5 7 2 false = true := by decide +kernel
theorem test6a : check small6 6 9 1 true = true := by decide +kernel
theorem test6b : check small6 6 9 2 false = true := by decide +kernel

theorem transfer5 (x : 8 ≤ k) (y : 5 ≤ m) (g : Off (Fin n) 5 k m) :
    Off (Word n) 6 (k+1) (m+2) := by
  obtain ⟨c,i,j⟩ := g
  exact ⟨route (by_shape small5) c,
    (certificate (by decide) test5a).step (free _) (by decide) (by omega) i,
    (certificate (by decide) test5b).step (free _) (by decide) (by omega) j⟩

theorem transfer6 (x : 8 ≤ k) (y : 7 ≤ m) (g : Off (Fin n) 6 k m) :
    Off (Word n) 7 (k+1) (m+2) := by
  obtain ⟨c,i,j⟩ := g
  exact ⟨route (by_shape small6) c,
    (certificate (by decide) test6a).step (free _) (by decide) (by omega) i,
    (certificate (by decide) test6b).step (free _) (by decide) (by omega) j⟩

#print axioms transfer5
#print axioms transfer6
end Bounds562.Step
