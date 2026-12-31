import ErdosGraph3.BicliqueSizeUpper
import ErdosGraph3.GapLocalBound

/-!
# Complete bipartite subgraphs as constraints

The two descriptions obtained by swapping the two parts give
the same set of unordered edge variables.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

def joined (G : SimpleGraph V) (P Q : Finset V) := ∀ i ∈ P, ∀ j ∈ Q, G.Adj i j

lemma joined.swap (h : joined G P Q) : joined G Q P := fun _ j _ i => (h _ i _ j).symm

lemma joined.disj (h : joined G P Q) : Disjoint P Q :=
  disjoint_left.mpr fun _ i j => (h _ i _ j).ne rfl

def cross (P Q : Finset V) : Finset (Sym2 V) :=
  (P ×ˢ Q).image fun e => s(e.1,e.2)

lemma mem_cross : s(x,y) ∈ cross P Q ↔ x ∈ P ∧ y ∈ Q ∨ y ∈ P ∧ x ∈ Q := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,g,f⟩ := mem_image.mp h
    obtain ⟨p,q⟩ := mem_product.mp g
    rcases Sym2.eq_iff.mp f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨p,q⟩
    exact Or.inr ⟨p,q⟩
  rintro (⟨p,q⟩|⟨p,q⟩)
  · exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨p,q⟩,rfl⟩
  exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨p,q⟩,Sym2.eq_swap⟩

lemma reverse (P Q : Finset V) : cross P Q = cross Q P := by
  ext e
  induction e with
  | _ x y =>
    rw [mem_cross,mem_cross]
    tauto

theorem joined.card (h : joined G P Q) : #(cross P Q) = #P * #Q := by
  rw [cross,card_image_of_injOn,card_product]
  rintro ⟨x,y⟩ u ⟨i,j⟩ v g
  rcases Sym2.eq_iff.mp g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact (disjoint_left.mp h.disj (mem_product.mp u).1 (mem_product.mp v).2).elim

lemma joined.sub [Fintype V] (h : joined G P Q) : cross P Q ⊆ G.edgeFinset := by
  intro e j
  obtain ⟨⟨x,y⟩,b,rfl⟩ := mem_image.mp j
  exact mem_edgeFinset.mpr (h _ (mem_product.mp b).1 _ (mem_product.mp b).2)
#print axioms mem_cross
#print axioms reverse
#print axioms joined.card
#print axioms joined.sub
end Bounds560.Local
