import ErdosGraph3.BicliqueLocalOutside

/-!
# When can an edge occur in both orientations?

A second use of the same opposite edge requires all four
vertices to span a clique.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

variable [Fintype V]

omit [Fintype V] in
lemma either {p q : V × V} (h : s(p.1,p.2) = s(q.1,q.2)) :
    p = q ∨ p = q.swap := by
  rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl (Prod.ext a b)
  exact Or.inr (Prod.ext a b)

lemma both {p : V × V} (u : p ∈ corners G x y) (v : p.swap ∈ corners G x y) :
    s(p.1,p.2) ∈ fours G x y := by
  obtain ⟨_,_,c,d,_⟩ := corner.mp u
  obtain ⟨_,_,a,b,_⟩ := corner.mp v
  exact mem_filter.mpr ⟨forget u,Sym2.forall_mem_pair.mpr ⟨⟨b,c.symm⟩,⟨d,a.symm⟩⟩⟩

lemma fibre (G : SimpleGraph V) (x y : V) (e : Sym2 V) :
    #({p ∈ corners G x y | s(p.1,p.2) = e}) ≤ 1 + if e ∈ fours G x y then 1 else 0 := by
  split
  · induction e with
    | _ i j =>
      refine le_trans (card_le_card (t := {(i,j),(j,i)}) ?_) ?_
      · intro p h
        rw [mem_insert,mem_singleton]
        exact either (q := (i,j)) (mem_filter.mp h).2
      exact (card_insert_le _ _).trans (by simp)
  rename_i l
  rw [add_zero]
  apply card_le_one.mpr
  intro p a q b
  obtain ⟨u,rfl⟩ := mem_filter.mp a
  obtain ⟨v,w⟩ := mem_filter.mp b
  rcases either w with f|f
  · exact f.symm
  exact (l (both u (f ▸ v))).elim
#print axioms both
#print axioms fibre
end Bounds560.Local
