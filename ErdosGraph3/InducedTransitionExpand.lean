import ErdosGraph3.InducedTransitionCost

/-!
# A maximal supported set away from the reservoir

If the gap were smaller than the reservoir, adding enough of it
would give the forbidden order. Maximality then rules out every
supported extension up to the size of the reservoir.
-/

noncomputable section
namespace Bounds614.Scale
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds614.Balls (minimum omitted)
variable {R W : Finset V}

lemma gap (g : Avoids G S k) (y : Y ⊆ S \ X) (b : X ⊆ S)
    (d : #Y ≤ k+1) (w : Sees G Y Y) (q : Sees G X Y) :
    #Y+#X ≤ k+1 := by
  by_contra! h
  obtain ⟨A,a,c⟩ := exists_subset_card_eq (s:=X) (show k+2-#Y ≤ #X by omega)
  have i : Disjoint Y A := disjoint_left.mpr fun _ r t => (mem_sdiff.mp (y r)).2 (a t)
  exact g (union_subset (y.trans sdiff_subset) (a.trans b))
    (by rw [card_union_of_disjoint i,c]; omega)
    ((w.union (q.mono a (Subset.refl _))).mono (Subset.refl _) subset_union_left)

theorem expand (g : Avoids G S k) (i : A ⊆ S) (a : #A ≤ k+1)
    (b : X ⊆ A) (q : Sees G A (A \ X)) (v : (A \ X).Nonempty) :
    ∃ Y ⊆ S \ X, Y.Nonempty ∧ #Y+#X ≤ k+1 ∧ Remote G Y ((S \ X) \ Y) (#X) := by
  let Z := (S \ X).powerset.filter
    (fun T => A \ X ⊆ T ∧ #T ≤ k+1 ∧ Sees G T T)
  have j : A \ X ⊆ S \ X := sdiff_subset_sdiff i (Subset.refl _)
  have n : Z.Nonempty := ⟨A \ X,mem_filter.mpr
    ⟨mem_powerset.mpr j,Subset.refl _,(card_le_card sdiff_subset).trans a,
      q.mono sdiff_subset (Subset.refl _)⟩⟩
  obtain ⟨Y,u,w⟩ := exists_max_image Z Finset.card n
  obtain ⟨y,p,d,l⟩ := mem_filter.mp u
  have c := mem_powerset.mp y
  have e := gap g c (b.trans i) d l (q.mono b p)
  refine ⟨Y,c,v.mono p,e,?_⟩
  intro T t h f o
  have z : Disjoint Y T := disjoint_left.mpr fun _ r t' => (mem_sdiff.mp (t t')).2 r
  have m := card_union_of_disjoint z
  have r := w (Y ∪ T) (mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset c (t.trans sdiff_subset)),p.trans subset_union_left,
      by omega,(l.mono (Subset.refl _) subset_union_left).union o⟩)
  have := card_pos.mpr h
  omega

#print axioms gap
#print axioms expand
end Bounds614.Scale
