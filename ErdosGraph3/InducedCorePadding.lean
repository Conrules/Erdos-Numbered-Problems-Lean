import ErdosGraph3.InducedCoreLarge

/-!
# Filling out a supported set to the forbidden size

Keep a fixed total dominating set in the core and at most
two further contacts per exterior vertex. Once these fit,
additional core vertices may be inserted freely.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

lemma admit_union (g : Avoids G S k) (i : Y ⊆ S) (j : X ⊆ S) (u : Disjoint X Y)
    (f : Sees G X (X ∪ Y)) (h : Sees G Y (X ∪ Y)) : #X+#Y ≠ k+2 := by
  intro b
  exact g (union_subset j i) ((card_union_of_disjoint u).trans b) (f.union h)

lemma pad (g : Avoids G S k) (i : C ⊆ S) (j : X ⊆ S \ C)
    (u : T ⊆ C) (f : Sees G C T) (h : Sees G X (C ∪ X))
    (d : #T + 3*#X ≤ k+2) : #C+#X ≤ k+1 := by
  by_contra! a
  obtain ⟨R,v,l,w⟩ := keep h
  have := card_union_le T R
  obtain ⟨D,q,r,b⟩ := exists_subsuperset_card_eq (union_subset u v)
    (by omega : #(T ∪ R) ≤ k+2-#X) (by omega)
  have x : Disjoint D X := Finset.disjoint_left.mpr fun _ e t => (mem_sdiff.mp (j t)).2 (r e)
  exact admit_union g (j.trans sdiff_subset) (r.trans i) x
    (f.mono r ((subset_union_left.trans q).trans subset_union_left))
    (w.mono (Subset.refl _) (union_subset_union (subset_union_right.trans q) (Subset.refl _)))
    (by omega)

lemma largest (G : SimpleGraph V) (S C : Finset V) (d : ℕ) :
    ∃ Y ⊆ S \ C, #Y ≤ d ∧ Sees G Y (C ∪ Y) ∧
      ∀ X ⊆ S \ C, #X ≤ d → Sees G X (C ∪ X) → #X ≤ #Y := by
  let F := (S \ C).powerset.filter fun X => #X ≤ d ∧ Sees G X (C ∪ X)
  have e : ∅ ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simp,by simp [Sees]⟩
  obtain ⟨Y,j,b⟩ := exists_max_image F card ⟨∅,e⟩
  obtain ⟨i,u,w⟩ := mem_filter.mp j
  exact ⟨Y,mem_powerset.mp i,u,w,fun X x y z => b X (mem_filter.mpr ⟨mem_powerset.mpr x,y,z⟩)⟩

#print axioms pad
#print axioms largest
end Bounds614
