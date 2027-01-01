import ErdosGraph3.ChromaStableRound
import ErdosGraph3.ChromaStableDrop
import ErdosGraph3.ChromaStableRestore

/-!
# A critical set with little surplus either has a large clique or shrinks

Use the rounded value r to look for many disjoint
independent sets of order r+1. If they exist, the size
of the next critical set drops by more than z. If they
do not, the near equality colouring gives a large clique.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

open Separator
variable [Fintype V]

lemma few (g : Critical G S k) (u : links G S S ≤ #S*(k+a))
    (v : 64 ≤ M) (p : 0 < z) (l : M^3*z ≤ k) (c : M^6*a ≤ z)
    (w : #S*a ≤ M^4*a*z) (e : r+1 ≤ 2*M) (m : r*k ≤ #S + 4*M*z)
    (h : ∃ T ⊆ S, #S ≤ #T + (r+1)*(M^4*a) ∧ Limited Gᶜ T r) :
    k < G.cliqueNum + M^6*a := by
  obtain ⟨T,i,b,j⟩ := h
  obtain ⟨B,t,f,o⟩ := trim g u i w p
  have q := exception v e a
  have d := reserve v l e
  have a1 : #S ≤ #B + M^6*a := by omega
  apply force_clique g.1 (t.trans i) a1 o (j.restrict t) (b := 8*M*z)
  · have x := Nat.mul_le_mul_right z (show r+1 ≤ 4*M by omega)
    linarith only [a1,c,x,m]
  · omega
  rw [add_mul,one_mul] at d
  omega

theorem step (g : Critical G S k) (u : links G S S ≤ #S*(k+a))
    (v : 64 ≤ M) (p : 0 < z) (l : M^3*z ≤ k) (c : M^6*a ≤ z)
    (f : #S ≤ M^4*z) (t : 0 < a) :
    k < G.cliqueNum + M^6*a ∨
    ∃ T ⊆ S, #T + z < #S ∧ Critical G T (k-M^4*a) := by
  obtain ⟨r,e,m,w⟩ := rounding v p l f
  have b := exception v e a
  have y := reserve v l e
  have q : M^4*a ≤ k := by omega
  have s : #S*a ≤ M^4*a*z := by linarith only [Nat.mul_le_mul_right a f]
  rcases extract g.1 q r with h|⟨T,i,j,d⟩
  · exact Or.inl (few g u v p l c s e m h)
  have pm : 0 < M := by omega
  exact Or.inr ⟨T,i,drop g u i d q j s (by positivity) w (by omega),d⟩

#print axioms few
#print axioms step
end Bounds87.Stable
