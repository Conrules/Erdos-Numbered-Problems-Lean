import ErdosGraph3.DegenerateLocal

/-!
# Allocating the edge budget to the remaining components

Count internal edges on both sides of a cut. The bound
for the second part applies even if it has cycles.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


variable [Fintype V]

lemma parts (G : SimpleGraph V) (P : Finset V) :
    edges G P + edges G Pᶜ ≤ G.edgeSet.ncard := by
  have u : #G.edgeFinset = G.edgeSet.ncard :=
    G.edgeFinset_card.trans Nat.card_eq_fintype_card.symm
  have h (D : Finset V) : 2*edges G D ≤ ∑ x ∈ D, deg G univ x := by
    rw [←twice]
    exact sum_le_sum fun _ _ => deg_mono G (subset_univ _) _
  have v := Nat.add_le_add (h P) (h Pᶜ)
  rw [sum_add_sum_compl,deg_sum,u] at v
  omega

lemma allocation [DecidableRel G.Adj] (c : G.IsNClique n A)
    (l : t < n) (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard ≤ n.choose 2+t)
    (i : A ⊆ P) : Fintype.card V ≤ 3*n ∧ edges G Pᶜ ≤ t ∧ edges G P ≤ n.choose 2+t := by
  have w : edges G A = n.choose 2 := inside_clique c.isClique c.card_eq
  have v := (shape_of_clique c.isClique c.card_eq b u).order
  have e := edges_mono G i
  have := parts G P
  omega

#print axioms parts
#print axioms allocation
end Bounds545.Sparse
