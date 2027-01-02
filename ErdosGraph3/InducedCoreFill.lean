import ErdosGraph3.InducedCoreShape

/-!
# Filling the central set with prescribed contacts

Any nonempty exterior set supported by itself and at most two
central contacts must have at least k vertices. A contact is
required to see an exterior vertex.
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

lemma fill (i : X ⊆ A) (p : #X ≤ 2) (w : 3 ≤ t) (b : t ≤ #A)
    (v : ∃ T ⊆ A, 5 ≤ #T ∧ Whole G A T) :
    ∃ C ⊆ A, X ⊆ C ∧ #C = t ∧
      ∀ x ∈ C, 2 ≤ deg G C x ∨ (x ∈ X ∧ 1 ≤ deg G C x) := by
  obtain ⟨T,m,r,f⟩ := v
  have := le_card_sdiff X T
  obtain ⟨D,j,l⟩ := exists_subset_card_eq (by omega : min 2 (t-#X) ≤ #(T \ X))
  have a : Disjoint X D :=
    Finset.disjoint_left.mpr fun _ y z => (mem_sdiff.mp (j z)).2 y
  have h := card_union_of_disjoint a
  have u := j.trans sdiff_subset
  obtain ⟨C,q,y,e⟩ := exists_subsuperset_card_eq (union_subset i (u.trans m)) (by omega) b
  refine ⟨C,y,subset_union_left.trans q,e,?_⟩
  have g : Whole G A D := fun x z => f _ (u z)
  intro x t'
  by_cases o : x ∈ D
  · have := g.degree o y
    exact Or.inl (by omega)
  have z := (g.sees (y t') o).trans (mono G (subset_union_right.trans q) x)
  by_cases s : 2 ≤ #D
  · exact Or.inl (s.trans z)
  have eq := eq_of_subset_of_card_le q (by omega)
  have ne := mem_union.mp (show x ∈ X ∪ D from eq.symm ▸ t')
  exact Or.inr ⟨ne.resolve_right o,by omega⟩

theorem Shape.long (g : Shape G A B k) (i : X ⊆ A) (p : #X ≤ 2)
    (j : Y ⊆ B) (e : Y.Nonempty) (h : Sees G Y (X ∪ Y))
    (l : ∀ x ∈ X, 1 ≤ deg G Y x) : k ≤ #Y := by
  by_contra! a
  have s := g.size
  have r := card_pos.mpr e
  obtain ⟨C,u,v,w,f⟩ := fill i p (by omega : 3 ≤ k+2-#Y) (by omega) g.many
  have d := g.disj.mono u j
  have y := h.mono (Subset.refl _) (union_subset_union v (Subset.refl _))
  apply admit_union g.avoid (j.trans subset_union_right) (u.trans subset_union_left)
    d _ y (by omega)
  intro x b
  rw [apart _ d]
  rcases f x b with q|⟨o,q⟩
  · omega
  have := l x o
  omega

#print axioms fill
#print axioms Shape.long
end Bounds614
