import ErdosGraph3.ShadowAngleHinge

/-!
# The loss of at least one crossing

Write a for the number of earlier neighbours of an edge.
If they meet it at two points, then there are at most
a−1 intersecting pairs between the two groups. Otherwise
the whole subfamily would violate the vertex lower bound.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

lemma Hinge.union (p : Hinge g x L) (i : L ⊆ H) (a : Shape H h) :
    #(g ∪ points L) ≤ #g + #L*(h+1) := by
  apply extend_many
  intro e m
  have r := card_union_add_card_inter g e
  rw [inter_comm,p m,card_singleton,a.size (i m)] at r
  omega

lemma overlap (g : Finset V) (L M : Finset (Finset V)) :
    #(points (insert g (L ∪ M))) + #g + #((points L ∩ points M) \ g) =
    #(g ∪ points L) + #(g ∪ points M) := by
  have a : (g ∪ points L) ∪ (g ∪ points M) = points (insert g (L ∪ M)) := by
    simp only [extend,points,union_biUnion]
    ext z
    simp only [mem_union]
    tauto
  have b : (g ∪ points L) ∩ (g ∪ points M) = g ∪ ((points L ∩ points M) \ g) := by
    ext z
    simp only [mem_union,mem_inter,Finset.mem_sdiff]
    tauto
  have v := card_union_add_card_inter (g ∪ points L) (g ∪ points M)
  rw [a,b,card_union_of_disjoint disjoint_sdiff_self_left.symm,← add_assoc] at v
  exact v

theorem hinge_bound (p : Hinge g x L) (q : Hinge g y M) (d : x ≠ y)
    (i : L ⊆ H) (j : M ⊆ H) (a : Shape H h) (l : Linear H h) (w : g ∈ H)
    (r : Disjoint L M) (s : g ∉ L ∪ M) (t : 1 ≤ #(L ∪ M))
    (u : Loose (insert g (L ∪ M)) h) : #(cells Meet L M) + 1 ≤ #(L ∪ M) := by
  have h1 := cross_count p q d i j a l
  have h2 := p.union i a
  have h3 := q.union j a
  have h4 := overlap g L M
  have h5 := a.size w
  have h6 := u (Subset.refl _) (by rw [card_insert_of_notMem s]; omega)
  rw [card_insert_of_notMem s,card_union_of_disjoint r,Nat.add_mul,Nat.add_mul,one_mul] at h6
  rw [Nat.mul_add,Nat.mul_one] at h2 h3
  rw [card_union_of_disjoint r]
  omega

#print axioms Hinge.union
#print axioms overlap
#print axioms hinge_bound
end Bounds1178.Angles
