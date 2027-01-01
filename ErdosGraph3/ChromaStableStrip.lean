import ErdosGraph3.ChromaStableCross

/-!
# Removing the clique reduces the independence bound

A large independent set outside the clique would leave
a clique vertex uncovered, so it could be extended.
The same union estimate controls the vertices to which
one colour cannot be assigned.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

def touched (G : SimpleGraph V) (X J : Finset V) :=
  J.biUnion fun y => X.filter (G.Adj y)

lemma mem_touched : x ∈ touched G X J ↔ ∃ y ∈ J, x ∈ X ∧ G.Adj y x := by
  simp only [touched,mem_biUnion,mem_filter]

lemma Cross.many (g : Cross G T X b) (e : J ⊆ T) :
    #(touched G X J) ≤ #J*b := by
  apply card_biUnion_le.trans
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := J) fun x i => g x (e i)

lemma strip (g : Cross G (S \ X) X b) (e : X ⊆ S)
    (u : Limited Gᶜ S (r+1)) (l : (r+1)*b < #X) :
    Limited Gᶜ (S \ X) r := by
  intro J j v
  have a : J ⊆ S := j.trans sdiff_subset
  have c := u a v
  have q := (g.many j).trans (Nat.mul_le_mul_right b c)
  obtain ⟨x,i,t⟩ := not_subset.mp
    (show ¬ X ⊆ touched G X J from fun w => l.not_ge ((card_le_card w).trans q))
  have h : x ∉ J := fun z => (mem_sdiff.mp (j z)).2 i
  have r : Gᶜ.IsClique (↑(insert x J) : Set V) := by
    rw [coe_insert]
    exact v.insert fun y m d =>
      ⟨d,fun f => t (mem_touched.mpr ⟨y,m,i,f.symm⟩)⟩
  have w := u (insert_subset (e i) a) r
  rw [card_insert_of_notMem h] at w
  omega

#print axioms Cross.many
#print axioms strip
end Bounds87.Stable
