import ErdosGraph3.ChromaStableBase

/-!
# A near equality case for the elementary independence bound

Extend any independent set while there is an uncovered
vertex. Near equality forces two nonadjacent vertices to
have few common neighbours.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

lemma outside (i : x ∈ S) (q : x ∉ cover G S T) (u : y ∈ T) : Gᶜ.Adj x y := by
  have t : x ≠ y := fun e => q (mem_cover.mpr ⟨y,u,mem_ball.mpr ⟨i,Or.inl e⟩⟩)
  exact ⟨t,fun g => q (mem_cover.mpr ⟨y,u,mem_ball.mpr ⟨i,Or.inr g.symm⟩⟩)⟩

lemma extend (i : x ∈ S) (q : x ∉ cover G S T) (v : Gᶜ.IsClique (T : Set V)) :
    Gᶜ.IsClique (↑(insert x T) : Set V) := by
  rw [coe_insert]
  exact v.insert fun _ j _ => outside i q j

lemma Low.remaining {T : Finset V} (l : Low G S D) (u : Limited Gᶜ S r) (e : T ⊆ S)
    (v : Gᶜ.IsClique (T : Set V)) :
    #S + #T * D ≤ #(cover G S T) + r*D := by
  by_cases a : S ⊆ cover G S T
  · exact Nat.add_le_add (card_le_card a) (Nat.mul_le_mul_right D (u e v))
  obtain ⟨x,i,q⟩ := not_subset.mp a
  have b : x ∉ T := fun j => q (self G e j)
  have z := Low.remaining l u (insert_subset i e) (extend i q v)
  rw [card_insert_of_notMem b,add_mul,one_mul,cover,biUnion_insert] at z
  have h : #(ball G S x ∪ cover G S T) ≤ D + #(cover G S T) :=
    (card_union_le _ _).trans (Nat.add_le_add_right (l x i) _)
  unfold cover at h ⊢
  omega
termination_by r - #T
decreasing_by
  have t := u (insert_subset i e) (extend i q v)
  rw [card_insert_of_notMem b] at t ⊢
  omega

lemma Low.overlap (l : Low G S D) (u : Limited Gᶜ S r) (p : r*D ≤ #S+b)
    (i : x ∈ S) (j : y ∈ S) (v : Gᶜ.Adj x y) :
    #(ball G S x ∩ ball G S y) ≤ b := by
  have a : ({x,y} : Finset V) ⊆ S := insert_subset i (singleton_subset_iff.mpr j)
  have c : Gᶜ.IsClique (↑({x,y} : Finset V) : Set V) := by
    rw [coe_insert,coe_singleton,isClique_pair]
    exact fun _ => v
  have h := l.remaining u a c
  rw [card_pair v.ne,cover,biUnion_insert,singleton_biUnion] at h
  have := card_union_add_card_inter (ball G S x) (ball G S y)
  have := Nat.add_le_add (l x i) (l y j)
  omega

#print axioms outside
#print axioms extend
#print axioms Low.remaining
#print axioms Low.overlap
end Bounds87.Stable
