import ErdosGraph3.TrianglePotentialSlope

/-!
# Triangle-free neighbourhoods

All degrees are relative to the current finite vertex set.
The red neighbourhood of each vertex is independent.
-/

noncomputable section
namespace Bounds544.Shearer
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {k m n d a b : ℕ}

abbrev deg (G : SimpleGraph V) (S : Finset V) (x : V) := #(near G S x)
def weight (G : SimpleGraph V) (S : Finset V) := ∑ x ∈ S, f (deg G S x)

lemma deg_add (G : SimpleGraph V) (i : x ∈ S) :
    deg G S x + 1 + deg Gᶜ S x = #S := by
  have w : ball G S x = insert x (near G S x) := by
    exact Subset.antisymm (ball_sub _ _ _) (insert_subset
      (mem_ball.mpr ⟨i,fun t => t.1 rfl⟩) (near_sub _ _ _))
  have a := complement G S x
  rwa [w,card_insert_of_notMem (by simp [near])] at a

lemma backward (i : x ∈ S) (j : y ∈ near G S x) : x ∈ near G S y :=
  mem_near.mpr ⟨i,(mem_near.mp j).2.symm⟩

lemma independent (g : Limited G S 2) (i : x ∈ S) :
    Gᶜ.IsClique (↑(near G S x) : Set V) := by
  have t : Limited G (near G S x) 1 :=
    g.drop (filter_subset _ _) i fun _ k => (mem_near.mp k).2
  refine fun y a z b l => ⟨l,fun v => ?_⟩
  have k : ({y,z} : Finset V) ⊆ near G S x := insert_subset a (singleton_subset_iff.mpr b)
  have p := t k (by simpa [l] using v)
  rw [card_pair l] at p
  omega

theorem degree_le (g : Avoid G S 2 k) (i : x ∈ S) : deg G S x ≤ k :=
  g.2 (filter_subset _ _) (independent g.1 i)

#print axioms deg_add
#print axioms backward
#print axioms independent
#print axioms degree_le
end Bounds544.Shearer
