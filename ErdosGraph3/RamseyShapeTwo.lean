import ErdosGraph3.RamseyShapeRamsey

/-!
# A two-colour (+2,+2) step at uniformity six for all targets

This gives the two-colour step asked for in Section 9, Question 2
of C. Lysenstøen, arXiv:2612.00040, with even uniformity six.
The non-caterpillar rule uses the two small certificates above.
When both targets are six, the input has at most five points and
the separate 32-point colouring applies. This is a finite transfer
for Erdős 562. It does not decide the tower-height conjecture.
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

theorem fixed_palette [Fintype V] (x : 6 ≤ k) (y : 6 ≤ m)
    (i : Avoid d 6 k true) (j : Avoid d 6 m false) :
    ∃ c : Finset (V → Bool) → Bool,
      Avoid c 7 (k+2) true ∧ Avoid c 7 (m+2) false := by
  have t : Off V 6 k m := ⟨d,i,j⟩
  have g : Off (Fin (Fintype.card V)) 6 k m := t.finite (by simp)
  exact (six_to_seven x y g).finite (W₀ := V → Bool) (by simp [Word])

theorem six_step (x : 6 ≤ k) (y : 6 ≤ m) :
    2^(Ramsey 6 k m - 1) < Ramsey 7 (k+2) (m+2) := by
  have p := predecessor (by omega : 0 < k) (by omega : 0 < m) 6
  exact threshold.mp (six_to_seven x y p).power

theorem six_diagonal (x : 6 ≤ k) :
    2^(R 6 k - 1) < R 7 (k+2) := by
  simpa only [diagonal] using six_step x x

theorem concrete : 32 < R 7 8 := by
  obtain ⟨c,h⟩ := Bins.small (show Fintype.card (Fin 32) ≤ 32 by simp)
  exact off_diag.mp ⟨c,h true,h false⟩

#print axioms fixed_palette
#print axioms six_step
#print axioms six_diagonal
#print axioms concrete
end Bounds562.Step
