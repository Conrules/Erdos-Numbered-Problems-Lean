import ErdosGraph3.InducedAssemblyLink

/-!
# The number of edges after attachment

The cross edges contribute exactly the number of attached vertices.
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

lemma edge_count (F : SimpleGraph U) (G : SimpleGraph V) (i : R ⊆ P) (j : z ∈ S) :
    #(edges (link F G R z) (P.disjSum S)) = #(edges F P) + #(edges G S) + #R := by
  have h := handshake (link F G R z) (P.disjSum S)
  have b : ∑ a ∈ P, (if a ∈ R ∧ z ∈ S then 1 else 0) = #R := by
    simp only [j,and_true,←card_filter]
    congr 1
    ext a
    exact mem_filter.trans (and_iff_right_of_imp fun t => i t)
  have c : ∑ x ∈ S, (if x = z then #(P ∩ R) else 0) = #R := by
    simp [j,inter_eq_right.mpr i]
  rw [sum_disjSum] at h
  simp_rw [left_deg,right_deg,sum_add_distrib,b,c,handshake] at h
  omega

lemma empty_edges (P : Finset U) : #(edges (⊥ : SimpleGraph U) P) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro v
  obtain ⟨e,i⟩ := card_pos.mp v
  obtain ⟨_,_,_,_,l,_⟩ := edge_rep i
  exact l

lemma full_edges (P : Finset U) : #(edges (⊤ : SimpleGraph U) P) = (#P).choose 2 := by
  have h := Bounds667.split (⊤ : SimpleGraph U) P
  simpa [empty_edges] using h

lemma empty_deg (P : Finset U) (a : U) : deg (⊥ : SimpleGraph U) P a = 0 := by
  simp [deg,near]

lemma full_deg (i : a' ∈ P) : deg (⊤ : SimpleGraph U) P a' + 1 = #P := by
  have h : near (⊤ : SimpleGraph U) P a' = P.erase a' := by
    ext y
    simp [mem_near,ne_comm,and_comm]
  rw [deg,h,card_erase_add_one i]

#print axioms edge_count
#print axioms full_edges
#print axioms full_deg
end Bounds614.Assembly
