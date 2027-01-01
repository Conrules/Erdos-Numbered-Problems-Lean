import ErdosGraph3.ShortCriticalPair

/-!
# Saving a vertex in the clique deficit estimate

Remove nonadjacent pairs until reaching the short-graph
case. For any k-uncolourable set of size at most k+2+r,
this gives a clique of size at least k+1−r.
-/

noncomputable section
namespace Bounds87.Short
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T U D A B : Finset V}
  {x y z : V} {k n t r s a b d : ℕ}

variable [Fintype V]

theorem deficit_one (h : ¬ Paint G S k) (w : #S ≤ k+2+r) :
    k+1 ≤ G.cliqueNum + r := by
  induction r generalizing S k with
  | zero =>
    obtain ⟨A,_,q⟩ := short h w
    simpa only [q.card_eq,Nat.add_zero] using q.isClique.card_le_cliqueNum
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      by_cases t : G.IsClique (S : Set V)
      · have l : k+1 < #S := lt_of_not_ge (fun j =>
          h (Stable.monotone (distinct_paint _ _) Subset.rfl j))
        have := t.card_le_cliqueNum
        omega
      obtain ⟨x,y,e,z⟩ := G.not_isClique_iff.mp t
      let T : Finset V := {x.val,y.val}
      have a : T ⊆ S := insert_subset x.property (singleton_subset_iff.mpr y.property)
      have b : Gᶜ.IsClique (T : Set V) := by
        rw [show T = {x.val,y.val} from rfl,coe_insert,coe_singleton,isClique_pair]
        exact fun u => ⟨u,z⟩
      have j := card_sdiff_add_card_eq_card a
      rw [show #T = 2 from card_pair (show x.val ≠ y.val from fun u => e (Subtype.ext u))] at j
      have y' : ¬ Paint G (S \ T) k := fun m => h (fresh m b)
      have := ih y' (by omega)
      omega

#print axioms deficit_one
end Bounds87.Short
