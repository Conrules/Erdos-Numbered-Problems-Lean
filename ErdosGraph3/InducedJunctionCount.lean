import ErdosGraph3.InducedJunctionGap

/-!
# The extremal count with a shared vertex

The operation saves a vertex and an edge relative to adding a bridge,
so the correction above the base term is unchanged.
-/

noncomputable section
namespace Bounds614.Junction
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

variable {F : SimpleGraph U} {P Q R : Finset U} {a' b' : U}

open Assembly (Witness link left_deg right_deg full_deg full_edges edge_count extend)
variable {o : U}

lemma count (G : SimpleGraph V) (j : z ∈ S) (i : o ∈ P) :
    #(edges (joinAt G S z o) ((S.erase z).disjSum P)) =
      #(edges G S) + (#P).choose 2 := by
  have w : near G S z ⊆ S.erase z := by
    intro x t
    obtain ⟨u,v⟩ := mem_near.mp t
    exact mem_erase.mpr ⟨v.ne.symm,u⟩
  have t := Bounds667.remove G j
  rw [deg] at t
  rw [joinAt,edge_count _ _ w i,full_edges]
  omega

theorem assemble (a : Gap G S z k) (j : z ∈ S) (l : k+#S ≤ n)
    (e : #(edges G S)+1 = #S+r) : Witness k n (target n k + r) := by
  let P := (univ : Finset (Fin (k+1)))
  let o : Fin (k+1) := 0
  have c := card_erase_add_one j
  have q : #P = k+1 := by simp [P]
  have w : Witness k (k+#S) ((k+1).choose 2 + #(edges G S)) := by
    refine ⟨_,_,_,avoid a j o q,by rw [card_disjSum,q]; omega,?_⟩
    rw [count G j (show o ∈ P from mem_univ _),q,add_comm]
  have b := extend w (by omega) (n-(k+#S))
  rw [Nat.add_sub_of_le l] at b
  rw [show target n k + r = (k+1).choose 2 + #(edges G S)+(n-(k+#S)) by
    unfold target; omega]
  exact b

#print axioms count
#print axioms assemble
end Bounds614.Junction
