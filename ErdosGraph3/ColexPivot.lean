import ErdosGraph3.ColexStability

/-!
# Finding a large opposite neighbourhood

If the host already has the diagonal Ramsey order, find
a monochromatic clique of size n. In that colour one
member sees at most the average incidence bound.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

lemma diagonal_block (h : RamseyGaps.diag (k+1) ≤ #S) (C : SimpleGraph W) :
    (∃ T ⊆ S, C.IsClique (T : Set W) ∧ #T = k+1) ∨
      ∃ T ⊆ S, Cᶜ.IsClique (T : Set W) ∧ #T = k+1 := by
  by_cases m : Limited C S k
  · exact .inr (block fun l => h.not_gt (Avoid.small (G := C) (m := k) (n := k) ⟨m,l⟩))
  exact .inl (block m)

lemma Light.point (a : Light C S n d z) (p : 0 < n) (v : T ⊆ S)
    (u : C.IsClique (T : Set W)) (w : #T = n) :
    ∃ x ∈ T, n * #(ball C S x) ≤ d*#S + n*z := by
  by_contra! h
  have g := sum_lt_sum_of_nonempty (card_pos.mp (w.symm ▸ p : 0 < #T)) h
  rw [sum_const,smul_eq_mul,←mul_sum,w] at g
  exact g.not_ge (Nat.mul_le_mul_left _ (a T v u w S))

lemma Shape.large_link [Fintype V] (g : Shape G (k+2) r f) (e : Safe G C)
    (s : 128*(r-1) ≤ k+1) (t : 16*f ≤ k+2) (S : Finset W) (x : W) :
    (#(near Cᶜ S x):ℝ) < R (k+2) (k+1) + loss (k+2) (cost (k+2) r f) +
      loss (k+2) (2*cost (k+2) r f) :=
  two_blocks (g.light e _) (g.link e.flip S x) (by omega) s (g.avoid e _) (by omega)

#print axioms diagonal_block
#print axioms Light.point
#print axioms Shape.large_link
end Bounds545
