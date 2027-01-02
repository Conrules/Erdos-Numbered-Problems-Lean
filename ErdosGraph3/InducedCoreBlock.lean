import ErdosGraph3.InducedCorePadding

/-!
# A nearly full set with no small supported extension

First find a large core. Then enlarge it by a maximal set of
supported vertices while staying below the forbidden size.
The padding argument rules out a short further extension.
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

/-- No nonempty small subset of B is supported after including A. -/
def Remote (G : SimpleGraph V) (A B : Finset V) (p : ℕ) :=
  ∀ ⦃X⦄, X ⊆ B → X.Nonempty → #X ≤ p → ¬ Sees G X (A ∪ X)

lemma remote_union (g : Avoids G S k) (p : 3000 ≤ k)
    (i : C ⊆ S) (d : Floor G C 145) (a : #C ≤ k+1) (b : k+1 ≤ #C+324)
    (u : Y ⊆ S \ C) (l : #Y ≤ k+1-#C) (z : Sees G Y (C ∪ Y))
    (w : ∀ B ⊆ S \ C, #B ≤ k+1-#C → Sees G B (C ∪ B) → #B ≤ #Y) :
    Remote G (C ∪ Y) (S \ (C ∪ Y)) (2*(k/16)) := by
  obtain ⟨T,s,j,f⟩ := dominate d
  intro X v e r h
  have x := card_pos.mpr e
  have v' : X ⊆ S \ C := fun y q => mem_sdiff.mpr
    ⟨(mem_sdiff.mp (v q)).1,fun t => (mem_sdiff.mp (v q)).2 (mem_union_left _ t)⟩
  have m : Disjoint Y X := Finset.disjoint_left.mpr
    fun y q t => (mem_sdiff.mp (v t)).2 (mem_union_right _ q)
  have q : Sees G (Y ∪ X) (C ∪ (Y ∪ X)) := by
    rw [←union_assoc]
    exact (z.mono (Subset.refl _) subset_union_left).union h
  have o := card_union_of_disjoint m
  have t := witness_size p a b j (a:=#(Y ∪ X)) (by omega)
  have c := pad g i (union_subset u v') s f q t
  have j' := w _ (union_subset u v') (by omega) q
  omega

theorem block (g : Avoids G S k) (h : #S ≤ 3*k) (p : 3000 ≤ k)
    (e : (k+1).choose 2 ≤ #(edges G S)) :
    ∃ A ⊆ S, #A ≤ k+1 ∧ k+1 ≤ #A+324 ∧ Remote G A (S \ A) (2*(k/16)) := by
  obtain ⟨C,i,d,a,b⟩ := large_core g h p e
  obtain ⟨Y,u,l,z,w⟩ := largest G S C (k+1-#C)
  refine ⟨C ∪ Y,union_subset i (u.trans sdiff_subset),?_,?_,
    remote_union g p i d a b u l z w⟩
  · have := card_union_le C Y
    omega
  have := card_le_card (show C ⊆ C ∪ Y from subset_union_left)
  omega

#print axioms remote_union
#print axioms block
end Bounds614
