import ErdosGraph3.ColexRoom

/-!
# Free components and the zero-boundary endpoint

With no crossings there is no gap assumption. A
monochromatic core in a counterexample would give a
too-large exceptional set, even when the off-core
graph has arbitrary edges.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

theorem Shape.separate [Fintype V] (g : Shape G n 0 f) (l : 180 ≤ n)
    (t : 64*f ≤ n) : diagonalGraphRamsey G ≤ RamseyGaps.diag n := by
  by_contra! a
  obtain ⟨D,v⟩ := counter a
  have z {C : SimpleGraph (Fin (RamseyGaps.diag n))} (u : Safe G C)
      {T : Finset (Fin (RamseyGaps.diag n))} (w : C.IsClique (T : Set _)) (i : #T = n) :
      False := by
    have y := g.sparse u w i univ
    simp [rich] at y
    have b := overhead l (by omega : 64*0 ≤ n) t
    unfold loss at b
    push_cast at b
    have m : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have q : 2^((n:ℝ)/3) ≤ (RamseyGaps.diag n:ℝ) :=
      (le_mul_of_one_le_left (by positivity) m).trans (gap_room l)
    linarith only [b,q,Nat.cast_nonneg (α := ℝ) (cost n 0 f),
      (Nat.cast_le (α := ℝ)).mpr y,show (0:ℝ) < 2^((n:ℝ)/4) by positivity]
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have j : RamseyGaps.diag (k+1) ≤ #(univ : Finset (Fin (RamseyGaps.diag n))) := by simp [e]
  rcases diagonal_block j D with ⟨T,_,w,i⟩|⟨T,_,w,i⟩
  · exact z v w (i.trans e.symm)
  exact z v.flip w (i.trans e.symm)

theorem Shape.gap [Fintype V] (g : Shape G n r f) (l : 180 ≤ n)
    (s : 128*r ≤ n) (t : 64*f ≤ n) (a : Room n r) :
    diagonalGraphRamsey G ≤ RamseyGaps.diag n := by
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r;exact g.separate l t
  exact g.exact l s t (by rwa [max_eq_right z])

#print axioms Shape.separate
#print axioms Shape.gap
end Bounds545
