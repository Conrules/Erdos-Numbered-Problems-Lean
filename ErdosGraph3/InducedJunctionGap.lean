import ErdosGraph3.InducedJunctionRemove

/-!
# Excluding the forbidden size after identification

If the exterior uses at least k vertices, at most two vertices can lie
in the clique. Only the common vertex can then be present.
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

lemma exterior_size (h : Floor (joinAt G S z o) (Y.disjSum P) 2)
    (a : Gap G S z k) (u : z ∈ S) (j : Y ⊆ S) (ne : Y.Nonempty) (v : z ∉ Y) : k ≤ #Y := by
  by_cases d : 2 ≤ deg G Y z
  · have w := supported h v d
    have q := (a (insert_subset u j) (insert_nonempty _ _) w).2.1 (mem_insert_self _ _)
    rw [card_insert_of_notMem v] at q
    omega
  obtain ⟨X,i,e,w⟩ := cycle_set ne (sparse_contact h v (by omega))
  exact (a (i.trans j) e w).1.trans (card_le_card i)

theorem avoid (a : Gap G S z k) (u : z ∈ S) (o : U) (b : #P = k+1) :
    Avoids (joinAt G S z o) ((S.erase z).disjSum P) k := by
  intro T d f h
  obtain ⟨i,j⟩ := subset_disjSum.mp d
  rw [←toLeft_disjSum_toRight (u:=T)] at h
  have m := card_le_card j
  have c := card_toLeft_add_card_toRight (u:=T)
  have v : z ∉ T.toLeft := fun l => notMem_erase _ _ (i l)
  have y := i.trans (erase_subset _ _)
  have l : T.toLeft.Nonempty := card_pos.mp (by omega)
  have t := exterior_size h a u y l v
  have s := alone h y (by omega)
  by_cases q : o ∈ T.toRight
  · have g := card_le_card s
    rw [card_singleton] at g
    have r := right h y q
    rw [if_pos rfl] at r
    have := card_pos.mpr (show T.toRight.Nonempty from ⟨_,q⟩)
    have w := supported h v (by omega)
    exact (a (insert_subset u y) (insert_nonempty _ _) w).2.2
      (by rw [card_insert_of_notMem v]; omega)
  have w := eq_empty_of_forall_notMem (s:=T.toRight)
    (fun _ r => q ((mem_singleton.mp (s r)) ▸ r))
  rw [w,card_empty] at c
  exact (a y l (off h q)).2.2 (by omega)

#print axioms exterior_size
#print axioms avoid
end Bounds614.Junction
