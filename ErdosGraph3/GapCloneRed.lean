import ErdosGraph3.GapCloneParts

/-!
# Red cliques in the extended colouring

Write A for the old vertices, Y for duplicate indices,
and X for the added clique indices. Without X a red clique
projects into the old graph. With both A and X each has
size at most one.
-/

noncomputable section
namespace RamseyGaps.Clone
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k m n a b : ℕ}
  {z : Fin k ↪ V} {A : Finset V} {X Y : Finset (Fin k)}

def Root (G : SimpleGraph V) (z : Fin k ↪ V) :=
  ∀ i j, i ≠ j → G.Adj (z i) (z j)

lemma project (g : G.IsClique (A : Set V)) (r : Root G z)
    (d : ∀ x ∈ A, ∀ i ∈ Y, G.Adj x (z i))
    (u : Limited G (A ∪ Y.map z) k) : #A+#Y ≤ k := by
  have b : Disjoint A (Y.map z) := by
    refine disjoint_left.mpr fun x a m => ?_
    obtain ⟨i,h,rfl⟩ := mem_map.mp m
    exact G.irrefl (d _ a i h)
  rw [←card_map (f := z) (s := Y),←card_union_of_disjoint b]
  apply u Subset.rfl
  intro x i y j e
  rcases mem_union.mp i with a|a <;> rcases mem_union.mp j with c|c
  · exact g a c e
  · obtain ⟨v,h,rfl⟩ := mem_map.mp c
    exact d x a v h
  · obtain ⟨v,h,rfl⟩ := mem_map.mp a
    exact (d y c v h).symm
  obtain ⟨v,h,rfl⟩ := mem_map.mp a
  obtain ⟨w,t,rfl⟩ := mem_map.mp c
  exact r v w (fun l => e (congrArg z l))

lemma red (z : Fin k ↪ V) (g : #A+#Y ≤ k)
    (h : #Y+2 ≤ k) (e : ∀ x ∈ A, ∀ i ∈ X, x = z i)
    (d : Disjoint Y X) : #A+#Y+#X ≤ k := by
  rcases X.eq_empty_or_nonempty with u|⟨i,u⟩
  · simpa [u] using g
  rcases A.eq_empty_or_nonempty with v|⟨x,v⟩
  · have w := card_le_univ (Y ∪ X)
    rw [card_union_of_disjoint d,Fintype.card_fin] at w
    simpa [v] using w
  have a : A ⊆ {z i} := fun _ j => mem_singleton.mpr (e _ j i u)
  have b : X ⊆ {i} := fun _ j =>
    mem_singleton.mpr (z.injective ((e x v _ j).symm.trans (e x v i u)))
  have l := card_le_card a
  have m := card_le_card b
  rw [card_singleton] at l m
  omega

#print axioms project
#print axioms red
end RamseyGaps.Clone
