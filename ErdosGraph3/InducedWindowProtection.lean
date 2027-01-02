import ErdosGraph3.InducedWindowCenter

/-!
# The enlarged range for small extensions

A variable size condition on the dominating set implies the absence
of small supported exterior sets. Here it allows radius floor(k/13).
-/

noncomputable section
namespace Bounds614.Window
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

lemma protected_core (g : Avoids G S k) (i : C ⊆ S) (a : #C ≤ k+1)
    (s : T ⊆ C) (f : Sees G C T) (j : #T + 3*(k+1-#C + r) ≤ k+2) :
    ∃ A ⊆ S, #C ≤ #A ∧ #A ≤ k+1 ∧ Remote G A (S \ A) r := by
  obtain ⟨Y,u,l,z,w⟩ := largest G S C (k+1-#C)
  refine ⟨C ∪ Y,union_subset i (u.trans sdiff_subset),
    card_le_card subset_union_left,?_,?_⟩
  · have := card_union_le C Y
    omega
  intro X v e b h
  have x := card_pos.mpr e
  have y : X ⊆ S \ C := fun _ q => mem_sdiff.mpr
    ⟨(mem_sdiff.mp (v q)).1,fun t => (mem_sdiff.mp (v q)).2 (mem_union_left _ t)⟩
  have m : Disjoint Y X := Finset.disjoint_left.mpr
    fun _ q t => (mem_sdiff.mp (v t)).2 (mem_union_right _ q)
  have q : Sees G (Y ∪ X) (C ∪ (Y ∪ X)) := by
    rw [←union_assoc]
    exact (z.mono (Subset.refl _) subset_union_left).union h
  have o := card_union_of_disjoint m
  have t := pad g i (union_subset u y) s f q (by omega)
  have := w _ (union_subset u y) (by omega) q
  omega

theorem guarantee (g : Avoids G S k) (h : 2*#S ≤ 7*k) (p : 3000 ≤ k)
    (e : (k+1).choose 2 ≤ #(edges G S)) :
    ∃ A ⊆ S, #A ≤ k+1 ∧ k+1 ≤ #A+280 ∧ Remote G A (S \ A) (2*(k/13)) := by
  obtain ⟨C,i,a,j,T,u,b,w⟩ := center g h p e
  obtain ⟨A,v,z,q,d⟩ := protected_core (r:=2*(k/13)) g i a u w (by omega)
  exact ⟨A,v,q,by omega,d⟩

#print axioms protected_core
#print axioms guarantee
end Bounds614.Window
