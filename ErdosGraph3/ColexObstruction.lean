import ErdosGraph3.ColexPivot

/-!
# An off-diagonal obstruction to any increase

If the Ramsey number exceeds R(n,n), there is a large
opposite neighbourhood. There one colour needs only
n-1 vertices for a clique block. Removing these blocks
in place of n-vertex blocks bounds the final order by
the off-diagonal number R(n,n-1).
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

lemma Shape.link_bound [Fintype V] (g : Shape G (k+2) r f) (e : Safe G C)
    (l : 180 ≤ k+2) (s : 128*r ≤ k+2) (t : 64*f ≤ k+2)
    (v : T ⊆ S) (u : C.IsClique (T : Set W)) (w : #T = k+2) :
    ((k:ℝ)+2)*#S < ((r-1:ℕ):ℝ)*#S + ((k:ℝ)+2)*
      ((R (k+2) (k+1):ℝ) + 2^(((k:ℝ)+2)/3)) := by
  obtain ⟨x,_,j⟩ := (g.light e S).point (by omega) v u w
  have a := (Nat.cast_le (α := ℝ)).mpr j
  have b := g.large_link e (by omega) (by omega) S x
  have c := overhead l (show 64*r ≤ k+2 by omega) t
  have d := congrArg (fun m : ℕ => (m:ℝ)) (RamseyGaps.Trace.complement C S x)
  push_cast at a b c d
  have j₀ : (0:ℝ) < k+2 := by positivity
  linarith only [a,mul_lt_mul_of_pos_left b j₀,mul_le_mul_of_nonneg_left c j₀.le,
    congrArg (fun y : ℝ => (k+2)*y) d,j₀]

theorem Shape.obstruction [Fintype V] (g : Shape G n r f)
    (l : 180 ≤ n) (s : 128*r ≤ n) (t : 64*f ≤ n)
    (a : RamseyGaps.diag n < diagonalGraphRamsey G) :
    (n:ℝ)*RamseyGaps.diag n < ((r-1:ℕ):ℝ)*RamseyGaps.diag n + n*((R n (n-1):ℝ) + 2^((n:ℝ)/3)) := by
  obtain ⟨k,p⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [add_comm] at p
  subst n
  obtain ⟨D,d⟩ := counter a
  have h : RamseyGaps.diag (k+1+1) ≤ #(univ : Finset (Fin (RamseyGaps.diag (k+2)))) := by simp
  rcases diagonal_block h D with ⟨T,v,u,w⟩|⟨T,v,u,w⟩
  · simpa using g.link_bound d l s t v u w
  simpa using g.link_bound d.flip l s t v u w

#print axioms Shape.link_bound
#print axioms Shape.obstruction
end Bounds545
