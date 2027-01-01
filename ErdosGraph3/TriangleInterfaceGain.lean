import ErdosGraph3.TriangleInterfaceBudget

/-!
# A four-point upper bound for local projection rules

A rule with no unused point is bounded by the number of
doubled labels. Otherwise the doubled labels induce a
matching and can be covered by two disjoint legal contacts.
This restriction does not give an upper bound on Ramsey
increments.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

variable (h : Rule G X H Y F)
include h

theorem Rule.three_used (m : Matching G (doubles F X)) (q : 3 ≤ #(doubles F X)) :
    3 + #(free F X Y) ≤ 4 := by
  have f (a b c : V) (x : a ∈ doubles F X) (y : b ∈ doubles F X) (z : c ∈ doubles F X)
      (i : a ≠ b) (j : a ≠ c) (k : b ≠ c) (t : ¬G.Adj a b) :
      3 + #(free F X Y) ≤ 4 := by
    have u := h.cost (insert_subset x (singleton_subset_iff.mpr y)) (singleton_subset_iff.mpr z)
      (two (original x) (original y) t) (one _ (original z)) (by simp [j.symm,k.symm])
    rwa [card_pair i,card_singleton] at u
  obtain ⟨a,b,c,x,y,z,i,j,k⟩ := two_lt_card_iff.mp q
  by_cases e : G.Adj a b
  · exact f a c b x z y j i k.symm fun t => k (m x y z e t)
  exact f a b c x y z i j k e

theorem Rule.four_used (m : Matching G (doubles F X)) (q : 4 ≤ #(doubles F X)) :
    4 + #(free F X Y) ≤ 4 := by
  have f (a b c d : V)
      (x : a ∈ doubles F X) (y : b ∈ doubles F X) (z : c ∈ doubles F X) (w : d ∈ doubles F X)
      (i : a ≠ b) (j : a ≠ c) (k : a ≠ d) (l : b ≠ c) (r : b ≠ d) (s : c ≠ d)
      (t : ¬G.Adj a b) (u : ¬G.Adj c d) : 4 + #(free F X Y) ≤ 4 := by
    have v := h.cost (insert_subset x (singleton_subset_iff.mpr y))
      (insert_subset z (singleton_subset_iff.mpr w)) (two (original x) (original y) t)
      (two (original z) (original w) u) (by simp [j.symm,k.symm,l.symm,r.symm])
    rwa [card_pair i,card_pair s] at v
  obtain ⟨a,b,c,d,x,y,z,w,i,j,k,l,r,s⟩ := three_lt_card_iff.mp q
  by_cases e : G.Adj a b
  · exact f a c b d x z y w j i k l.symm s r (fun t => l (m x y z e t))
      (fun t => k (m y x w e.symm t))
  by_cases g : G.Adj c d
  · exact f a c b d x z y w j i k l.symm s r (fun t => k (m z x w t.symm g))
      (fun t => l (m w y z t.symm g.symm))
  exact f a b c d x y z w i j k l r s e g

theorem Rule.gain : #Y ≤ #X + 4 := by
  have a := h.account
  have p := h.at_most_four
  have u := h.free_size
  rcases (free F X Y).eq_empty_or_nonempty with z|⟨w,t⟩
  · rw [z,card_empty] at a;omega
  have m := h.unused t
  have q := h.three_used m
  have r := h.four_used m
  omega

#print axioms Rule.three_used
#print axioms Rule.four_used
#print axioms Rule.gain
end Bounds544.Interface
