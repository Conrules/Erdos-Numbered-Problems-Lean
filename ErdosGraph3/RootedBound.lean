import ErdosGraph3.RootedAlternative
import ErdosGraph3.RootedReserve

/-!
# Exact Ramsey comparison for arbitrary attached forests

The core can have arbitrary edges. If fewer than n more
vertices can be added to that core with at most one
earlier neighbour per vertex, the upper bound R(n,n)
holds for n at least 128. This implies the comparison
in Erdős 545 for such patterns at every allowed t.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}

open Bounds87

variable [Fintype V] [Fintype Z]

theorem Pattern.bound (g : Pattern G A B) (h : Pattern H L M)
    (s : A ∪ B = univ) (t : L ∪ M = univ)
    (p : #A ≤ n) (q : #L ≤ n) (r : reserve n (#A+#L) ≤ N) (l : R #A #L ≤ N) :
    graphRamsey G H ≤ N := by
  have u : 0 < N := by
    have y := reserve_room (#A+#L) p g.small
    have a := g.small
    omega
  let w : Nonempty (Fin N) := ⟨⟨0,u⟩⟩
  apply hit_upper
  intro C
  have b : #(univ : Finset (Fin N)) = N := by simp
  rcases alternatives g h p q (r.trans b.ge) (l.trans b.ge) C with e|e
  · rw [s] at e;exact .inl e.copy
  rw [t] at e;exact .inr e.copy

omit [Fintype Z] in
theorem Pattern.diagonal (g : Pattern G A B) (s : A ∪ B = univ)
    (p : 128 ≤ n) (w : #A = n) : diagonalGraphRamsey G ≤ RamseyGaps.diag n :=
  g.bound g s s w.le w.le (by rw [w];exact reserve_le p) (by rw [w];exact le_rfl)

omit [Fintype Z] in
theorem erdos_545_forest (p : 128 ≤ n) (w : #A = n)
    (u : #(univ \ A) < n) (z : Grows G A (univ \ A)) (t : ℕ) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) := by
  have g : Pattern G A (univ \ A) := ⟨sdiff_disjoint.symm,u.trans_eq w.symm,z⟩
  exact (g.diagonal (by ext; simp) p w).trans (target_lower n t)

#print axioms Pattern.bound
#print axioms Pattern.diagonal
#print axioms erdos_545_forest
end Bounds545.Forest
