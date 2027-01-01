import ErdosGraph3.ColexRemoval

/-!
# Finite additive stability of the diagonal bound

For a pattern with at most n core vertices, up to f
others and at most r attachment vertices, the excess
over the ordinary diagonal number is bounded explicitly.
The cost term retains the exact binomial coefficients.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

lemma counter (h : N < diagonalGraphRamsey G) :
    ∃ D : SimpleGraph (Fin N), Safe G D := by
  by_contra! e
  apply h.not_ge
  refine hit_upper fun D => ?_
  by_contra b
  exact e D (not_or.mp b)

lemma upper_real (h : 0 ≤ p)
    (a : ∀ {N : ℕ} (D : SimpleGraph (Fin N)), Safe G D → (N:ℝ) < p) :
    (diagonalGraphRamsey G:ℝ) ≤ p+1 := by
  by_cases v : diagonalGraphRamsey G = 0
  · rw [v,Nat.cast_zero];linarith
  obtain ⟨l,t⟩ := Nat.exists_eq_succ_of_ne_zero v
  obtain ⟨D,d⟩ := counter (show l < diagonalGraphRamsey G by omega)
  rw [t,Nat.cast_succ]
  linarith only [a D d]

lemma loss_pos (n z : ℕ) : 0 < loss n z := by unfold loss; positivity

theorem Shape.finite [Fintype V] (g : Shape G n r f)
    (l : 0 < n) (s : 128*(r-1) ≤ n) (t : 16*f ≤ n) :
    (diagonalGraphRamsey G:ℝ) ≤ diag n + 2*loss n (cost n r f) + 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  refine upper_real (by have := loss_pos (k+1) (cost (k+1) r f);positivity) ?_
  intro N D e
  have h := two_blocks (g.light e univ) (g.light e.flip _) s s (g.avoid e _)
    (show 16*(k+1+f) ≤ 17*(k+1) by omega)
  rw [card_univ,Fintype.card_fin] at h
  unfold RamseyGaps.diag
  linarith only [h]

#print axioms counter
#print axioms upper_real
#print axioms Shape.finite
end Bounds545
