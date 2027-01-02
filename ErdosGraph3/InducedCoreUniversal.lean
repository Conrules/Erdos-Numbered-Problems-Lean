import ErdosGraph3.InducedCoreCounts

/-!
# Universal vertices in an almost complete subgraph

An absent edge prevents at most two vertices from being
universal within the selected set.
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

def Whole (G : SimpleGraph V) (A T : Finset V) :=
  ∀ x ∈ T, ∀ y ∈ A, x ≠ y → G.Adj x y

theorem many_whole (G : SimpleGraph V) (A : Finset V) :
    ∃ T ⊆ A, #A ≤ #T+2*#(edges Gᶜ A) ∧ Whole G A T := by
  let W := (edges Gᶜ A).biUnion id
  have b : #W ≤ #(edges Gᶜ A)*2 := by
    exact card_biUnion_le_card_mul _ _ _ (fun E i => (Bounds667.two i).le)
  refine ⟨A \ W,sdiff_subset,?_,?_⟩
  · have := card_le_card (inter_subset_right (s₁:=A) (s₂:=W))
    have h := card_sdiff_add_card_inter A W
    omega
  intro x i y j h
  obtain ⟨u,v⟩ := mem_sdiff.mp i
  by_contra l
  have t : Gᶜ.Adj x y := ⟨h,l⟩
  exact v (mem_biUnion.mpr ⟨{x,y},to_pair u j t,mem_insert_self _ _⟩)

lemma Whole.degree (w : Whole G A T) (i : x ∈ T) (b : X ⊆ A) :
    #X ≤ deg G X x + 1 := by
  have e : X ⊆ insert x (near G X x) := by
    intro y j
    rcases eq_or_ne y x with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_near.mpr ⟨j,w x i y (b j) h.symm⟩)
  exact (card_le_card e).trans (card_insert_le _ _)

lemma Whole.sees (w : Whole G A T) (i : x ∈ A) (p : x ∉ T) :
    #T ≤ deg G T x :=
  contained (Subset.refl _) fun _ j =>
    (w _ j _ i (fun h => p (h ▸ j))).symm

#print axioms many_whole
#print axioms Whole.degree
#print axioms Whole.sees
end Bounds614
