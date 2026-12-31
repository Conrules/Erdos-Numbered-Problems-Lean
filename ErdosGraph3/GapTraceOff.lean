import ErdosGraph3.GapTraceHeavy
import ErdosGraph3.GapTraceNear

/-!
# Erdős 1030: an absolute upper bound in the near-diagonal case

Every k ≥ 1 satisfies R(k+1,k) ≤ 24 R(k,k). The proof uses
the trace estimate and an exponential lower bound for the
diagonal Ramsey number. The question of convergence to a
value strictly larger than one remains open.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

theorem offdiag_small (g : Avoid G S (m+1) m) : #S < 24 * diag (m+1) := by
  by_contra! h
  have b : Avoid G S (m+1) (m+1) :=
    ⟨g.1,fun _ t c => (g.2 t c).trans (Nat.le_succ _)⟩
  obtain ⟨x,i,e⟩ := heavy b (Nat.succ_pos _) (wide (Nat.succ_pos _) h)
  exact e.not_ge ((Nat.mul_le_mul_left _ (offdiag_ball g i)).trans h)

/-- A uniform bound on the quotient in Erdős 1030. -/
theorem near_diagonal (h : 1 ≤ k) : R (k+1) k ≤ 24 * diag k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  apply Forces.upper
  intro G g
  have l := offdiag_small g
  simp at l
#print axioms offdiag_small
#print axioms near_diagonal
end RamseyGaps.Trace
