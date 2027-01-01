import ErdosGraph3.LocalDensityEdges

/-!
# Two ways to use H

Any graph with the required local condition gives an upper bound.
Conversely, whenever the bound H ≤ n is strict, a graph witnesses
this upper bound with equality.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

def Limit (G : SimpleGraph V) (p r : ℕ) :=
  ∀ S : Finset V, #S = p → #(edges G S) ≤ r

lemma local_iff (e : r+q = p.choose 2) :
    LocallyDense p q Gᶜ ↔ Limit G p r := by
  unfold LocallyDense Limit
  refine forall_congr' fun S => forall_congr' fun h => ?_
  rw [← card_edges]
  have t := split G S
  rw [h] at t
  omega

theorem H_le (p q n : ℕ) : H p q n ≤ n := Nat.findGreatest_le n

theorem H_upper {G : SimpleGraph (Fin n)}
    (h : LocallyDense p q G) (g : Limited G univ k) : H p q n ≤ k := by
  by_contra! l
  have a : ∀ J : SimpleGraph (Fin n), LocallyDense p q J → ¬ J.CliqueFree (H p q n) :=
    Nat.findGreatest_spec
      (P := fun m => ∀ J : SimpleGraph (Fin n), LocallyDense p q J → ¬ J.CliqueFree m)
      (Nat.zero_le n) fun J _ e => e ∅ ⟨by simp,rfl⟩
  exact a G h ((limited_iff.mp g).mono l)

theorem H_witness (t : H p q n < n) :
    ∃ G : SimpleGraph (Fin n), LocallyDense p q G ∧ Limited G univ (H p q n) := by
  by_contra! e
  have a : H p q n + 1 ≤ H p q n := by
    refine Nat.le_findGreatest t fun G g h => ?_
    exact e G g (limited_iff.mpr h)
  omega

lemma H_pos (e : 1 ≤ n) : 1 ≤ H p q n := by
  by_contra! t
  obtain ⟨G,_,a⟩ := H_witness (t.trans_le e)
  exact t.not_ge (a.pos (mem_univ ⟨0,e⟩))
#print axioms local_iff
#print axioms H_le
#print axioms H_upper
#print axioms H_witness
#print axioms H_pos
end Bounds667
