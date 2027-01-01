import ErdosGraph3.ColexEmbed
import ErdosGraph3.GapRamseyBinomial

/-!
# Controlling common neighbourhoods in a counterexample

For a clique on n or more vertices and any r of its members,
the common neighbourhood outside the clique contains neither
the required second clique nor a large opposite clique.
The binomial Ramsey bound is sufficient here.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

def Safe (G : SimpleGraph V) (C : SimpleGraph W) :=
  G.Free C ∧ G.Free Cᶜ

lemma Safe.flip (e : Safe G C) : Safe G Cᶜ := ⟨e.2,by rw [compl_compl]; exact e.1⟩

variable [Fintype V]

lemma Shape.order (g : Shape G n r f) : Fintype.card V ≤ n+f := by
  obtain ⟨A,_,_,l,_,h,_⟩ := g
  have t := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ] at t
  omega

lemma copy_in_clique (G : SimpleGraph V) (c : C.IsClique (S : Set W))
    (h : Fintype.card V ≤ #S) : G ⊑ C := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card S by simpa)
  let j := e.trans (Function.Embedding.subtype (· ∈ S))
  exact ⟨⟨⟨j,fun {x y} a => c (e x).property (e y).property
    (j.injective.ne a.ne)⟩,j.injective⟩⟩

lemma Shape.limited (g : Shape G n r f) (e : G.Free C) (S : Finset W) :
    Limited C S (n+f) := by
  intro T _ t
  by_contra! b
  exact e (copy_in_clique G t (g.order.trans b.le))

lemma Shape.avoid (g : Shape G n r f) (e : Safe G C) (S : Finset W) :
    Avoid C S (n+f) (n+f) := ⟨g.limited e.1 _,g.limited e.2 _⟩

/-- Common neighbours strictly outside a prescribed clique. -/
def pool (C : SimpleGraph W) (B S Q : Finset W) :=
  (B \ S).filter fun y => ∀ x ∈ Q, C.Adj x y

theorem Shape.common (g : Shape G n r f) (e : Safe G C)
    (w : C.IsClique (S : Set W)) (s : n ≤ #S)
    (u : Q ⊆ S) (a : r ≤ #Q) (B : Finset W) :
    #(pool C B S Q) < (n+2*f).choose f := by
  have l : Limited C (pool C B S Q) f := by
    intro T h t
    by_contra! b
    apply e.1
    refine g.embed s b.le u a ?_ w t ?_
    · exact disjoint_left.mpr fun _ i j => (mem_sdiff.mp (mem_filter.mp (h j)).1).2 i
    exact fun _ i _ j => (mem_filter.mp (h j)).2 _ i
  have b : Avoid C (pool C B S Q) f (n+f) := ⟨l,g.limited e.2 _⟩
  rw [show n+2*f = f+(n+f) by omega]
  exact b.binomial

#print axioms Shape.order
#print axioms copy_in_clique
#print axioms Shape.avoid
#print axioms Shape.common
end Bounds545
