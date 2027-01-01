import ErdosGraph3.ChromaStableClique

/-!
# Few edges leaving a maximum clique at each vertex

Every outside vertex misses a vertex of the maximum
clique. Its neighbours in that clique therefore count
toward an overlap of two nonadjacent neighbourhoods.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

def Cross (G : SimpleGraph V) (S X : Finset V) (b : ℕ) :=
  ∀ x ∈ S, #(X.filter (G.Adj x)) ≤ b

lemma incl (v : G.IsClique (X : Set V)) (e : X ⊆ S)
    (i : x ∈ X) : X ⊆ ball G S x := by
  intro y j
  refine mem_ball.mpr ⟨e j,?_⟩
  exact (eq_or_ne y x).imp_right (fun h => v i j h.symm)

lemma Low.out (l : Low G S D) (v : G.IsClique (X : Set V)) (e : X ⊆ S)
    (p : D ≤ #X+b) : Cross G X (S \ X) b := by
  intro x i
  have a : (S \ X).filter (G.Adj x) ⊆ ball G S x \ X := by
    intro y j
    obtain ⟨j,t⟩ := mem_filter.mp j
    obtain ⟨w,r⟩ := mem_sdiff.mp j
    exact mem_sdiff.mpr ⟨mem_ball.mpr ⟨w,Or.inr t⟩,r⟩
  have u := card_le_card a
  have := l x (e i)
  rw [card_sdiff_of_subset (incl v e i)] at u
  omega

lemma Low.cross (l : Low G S D) (u : Limited Gᶜ S r) (p : r*D ≤ #S+b)
    (v : G.IsClique (X : Set V)) (e : X ⊆ S) (g : Limited G S #X) :
    Cross G (S \ X) X b := by
  intro x i
  obtain ⟨a,h⟩ := mem_sdiff.mp i
  have q : ∃ y ∈ X, Gᶜ.Adj x y := by
    by_contra! w
    have t : G.IsClique (↑(insert x X) : Set V) := by
      rw [coe_insert]
      exact v.insert fun y j d => Classical.byContradiction fun z => w y j ⟨d,z⟩
    have z := g (insert_subset a e) t
    rw [card_insert_of_notMem h] at z
    omega
  obtain ⟨y,j,t⟩ := q
  refine (card_le_card ?_).trans (l.overlap u p a (e j) t)
  intro z m
  obtain ⟨s,o⟩ := mem_filter.mp m
  exact mem_inter.mpr ⟨mem_ball.mpr ⟨e s,Or.inr o⟩,incl v e j s⟩

#print axioms incl
#print axioms Low.out
#print axioms Low.cross
end Bounds87.Stable
