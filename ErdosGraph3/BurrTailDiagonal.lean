import ErdosGraph3.BurrTailSingle

/-!
# Simultaneous two-neighbour extensions at the diagonal

Either colour may give the clique. On deleting it, the
opposite monochromatic cliques are smaller by one and
the one-sided argument applies in the remaining set.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


lemma Thin.with_clique (h : Thin C S n) (l : Thin Cᶜ S n)
    (p : 5 ≤ n) (w : R n n ≤ #S) (i : X ⊆ S)
    (c : C.IsClique (X : Set W)) (s : #X = n) : False := by
  have j := card_sdiff_add_card_eq_card i
  have g := RamseyGaps.Clone.step p (by omega : 2 ≤ n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at g
  apply (h.restrict (sdiff_subset : S \ X ⊆ S)).one p (by omega : 3 ≤ n-1)
    (by omega) (by omega)
  rw [show n-1-1 = n-2 by omega]
  exact h.twice i c s l (by omega)

theorem Thin.both (h : Thin C S n) (l : Thin Cᶜ S n)
    (p : 5 ≤ n) (w : R n n ≤ #S) : False := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rcases diagonal_block (k := k) w C with ⟨X,i,c,s⟩|⟨X,i,c,s⟩
  · exact h.with_clique l p w i c s
  exact l.with_clique (by rwa [compl_compl]) p w i c s

#print axioms Thin.with_clique
#print axioms Thin.both
end Bounds545.Bridge
