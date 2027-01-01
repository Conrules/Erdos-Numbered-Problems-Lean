import ErdosGraph3.ChromaStableOne
import ErdosGraph3.ChromaStableBudget

/-!
# Iterating the critical set estimate

At each step the palette and the surplus change, while
their sum stays constant. Thus the same bound on internal
average degrees remains available at every later step.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

open Separator
variable [Fintype V]

def Sparse (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ∀ T ⊆ S, links G T T ≤ #T*k

theorem descent (g : Critical G S k) (u : Sparse G S (k+a))
    (v : 64 ≤ M) (p : 0 < z) (l : M^3*z + fee M i*a ≤ k)
    (c : fee M i*a ≤ z) (f : #S ≤ M^4*z) (t : 0 < a) (w : #S ≤ i*z) :
    k < G.cliqueNum + fee M i*a := by
  induction i generalizing S k a with
  | zero =>
    rw [zero_mul] at w
    have := g.long
    omega
  | succ i ih =>
    have q := fee_next v i a
    rcases step g (u S le_rfl) v p (by omega) (q.trans c) f t with b|⟨T,e,h,b⟩
    · omega
    have m := fee_step v i a
    have d : Sparse G T (k-M^4*a+(a+M^4*a)) := by
      rw [show k-M^4*a+(a+M^4*a) = k+a by omega]
      exact fun _ j => u _ (j.trans e)
    have r := card_le_card e
    rw [Nat.succ_mul] at w
    have j := ih b d (by omega) (by omega) (r.trans f) (by omega) (by omega)
    omega

#print axioms descent
end Bounds87.Stable
