import ErdosGraph3.InducedWindowBounds

/-!
# Identifying one vertex with a clique vertex

Here we save one vertex by identifying two vertices instead of adding
a bridge. We first describe the interaction with the clique.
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

/-- A set of minimum degree two has at least k vertices, has more if
it uses z, and cannot have k+2 vertices. -/
def Gap (G : SimpleGraph V) (S : Finset V) (z : V) (k : ℕ) :=
  ∀ ⦃Y⦄, Y ⊆ S → Y.Nonempty → Floor G Y 2 →
    k ≤ #Y ∧ (z ∈ Y → k < #Y) ∧ #Y ≠ k+2

def joinAt (G : SimpleGraph V) (S : Finset V) (z : V) (o : U) :=
  link G ⊤ (near G S z) o

lemma contacts (G : SimpleGraph V) (z : V) (j : Y ⊆ S) :
    #(Y ∩ near G S z) = deg G Y z := by
  have b : Y ∩ near G S z = near G Y z := by
    ext x
    simp only [mem_inter,mem_near]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,j h.1,h.2⟩⟩
  rw [b,deg]

lemma neighbors (G : SimpleGraph V) (z : V) (v : z ∉ Y) (x : V) :
    deg G (insert z Y) x = (if G.Adj z x then 1 else 0) + deg G Y x := by
  rw [←singleton_union,apart _ (disjoint_singleton_left.mpr v)]
  simp only [deg,near,card_filter,sum_singleton]
  exact congrArg (· + _) (if_congr (G.adj_comm x z) rfl rfl)

lemma right (h : Floor (joinAt G S z o) (Y.disjSum P) 2) (j : Y ⊆ S)
    (i : a' ∈ P) :
    3 ≤ (if a' = o then deg G Y z else 0) + #P := by
  have b := h _ (inr_mem_disjSum.mpr i)
  rw [joinAt,right_deg,contacts G z j] at b
  have := full_deg i
  omega

lemma alone (h : Floor (joinAt G S z o) (Y.disjSum P) 2) (j : Y ⊆ S)
    (v : #P ≤ 2) : P ⊆ {o} := by
  intro a i
  have b := right h j i
  apply mem_singleton.mpr
  by_contra l
  rw [if_neg l] at b
  omega

#print axioms contacts
#print axioms neighbors
#print axioms right
#print axioms alone
end Bounds614.Junction
