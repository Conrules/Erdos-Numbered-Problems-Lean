import ErdosGraph3.SquaresBound

/-!
# Erdős 766 at six vertices and seven edges

B₂ is one eligible fixed pattern. Hence its ordinary Turán
number bounds the minimum for fixed patterns from above.
Subtract one from the variable forcing threshold for the
same comparison. No assumption of optimality of B₂ is used.
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

open scoped ENat

theorem extremal_sq (n : ℕ) :
    factor^2*(extremalNumber n book:ℝ)^2 ≤ (n:ℝ)^3+38*n*extremalNumber n book := by
  obtain ⟨G,f,t⟩ := maximal_free n (H := book) (by rw [book_size]; decide)
  have w := quadratic (G := G) f
  rw [Fintype.card_fin,t] at w
  exact w

theorem extremal_book (n : ℕ) :
    (extremalNumber n book:ℝ) ≤ (2-Real.sqrt 2)*n*Real.sqrt n + 14*n := by
  obtain ⟨G,f,t⟩ := maximal_free n (H := book) (by rw [book_size]; decide)
  have w := ordinary (G := G) f
  rw [Fintype.card_fin,t] at w
  exact w

theorem erdos_766_6_7 (n : ℕ) :
    ∃ m : ℕ, (m : ℕ∞) = minExtremalNumber n 6 7 ∧
      (m:ℝ) ≤ (2-Real.sqrt 2)*n*Real.sqrt n + 14*n ∧
      forcingNumber n 6 7 ≤ m+1 := by
  obtain ⟨H,_,t⟩ := minimum n (k := 6) (l := 7) (by decide)
  have q : extremalNumber n H ≤ extremalNumber n book := by
    exact_mod_cast t.le.trans (by_pattern _ book_size)
  have w : forcingNumber n 6 7 - 1 ≤ extremalNumber n H := by
    exact_mod_cast (variable_le_fixed n 6 7).trans t.ge
  exact ⟨_,t,(Nat.cast_le.mpr q).trans (extremal_book n),by omega⟩

#print axioms extremal_sq
#print axioms extremal_book
#print axioms erdos_766_6_7
end Bounds766.Squares
