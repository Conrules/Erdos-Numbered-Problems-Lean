import ErdosGraph3.InducedAssemblyCount

/-!
# Adding pendant vertices

Any nonempty witness extends one edge per extra vertex.
In particular, extending a clique realizes the base term.
-/

noncomputable section
namespace Bounds614.Assembly
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

variable {F : SimpleGraph U} {P Q R : Finset U} {a' b' : U}

lemma leaves (h : Avoids G S k) (z : V) (P : Finset U) :
    Avoids (link ⊥ G P z) (P.disjSum S) k := by
  intro T u d b
  obtain ⟨_,v⟩ := subset_disjSum.mp u
  rw [←toLeft_disjSum_toRight (u:=T)] at b
  have w : T.toLeft = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a i
    have f := b _ (inl_mem_disjSum.mpr i)
    rw [left_deg,empty_deg] at f
    split at f <;> omega
  rw [w] at b
  have := card_toLeft_add_card_toRight (u:=T)
  rw [w,card_empty] at this
  apply h v (by omega)
  intro y i
  have t := b _ (inr_mem_disjSum.mpr i)
  rw [right_deg] at t
  simpa using t

theorem extend (w : Witness k n m) (p : 0 < n) (t : ℕ) :
    Witness k (n+t) (m+t) := by
  obtain ⟨V,G,S,h,u,v⟩ := w
  obtain ⟨z,j⟩ := card_pos.mp (p.trans_eq u.symm)
  let P : Finset (Fin t) := univ
  refine ⟨_,_,_,leaves h z P,?_,?_⟩
  · simp [card_disjSum,P,u,add_comm]
  rw [edge_count _ _ (Subset.refl _) j,empty_edges,v]
  simp [P]

theorem base (l : k+1 ≤ n) : Witness k n (target n k) := by
  have w : Witness k (k+1) ((k+1).choose 2) := by
    let D := (univ : Finset (Fin (k+1)))
    have v : #D = k+1 := by simp [D]
    refine ⟨_,⊤,D,?_,v,(full_edges D).trans (by rw [v])⟩
    intro A i e _
    have := card_le_card i
    omega
  have q := extend w (by omega) (n-(k+1))
  rwa [Nat.add_sub_of_le l] at q

#print axioms leaves
#print axioms extend
#print axioms base
end Bounds614.Assembly
