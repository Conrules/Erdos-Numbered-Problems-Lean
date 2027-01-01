import ErdosGraph3.SquareThinMixed

/-!
# The tag of each erased edge determines one bit

If S is independent after switching, no triangle of the original
graph is contained in S. Every edge inside S then has a distinct
tag, and the bits on all those tags are forced.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w u : V} {n N m k p q r t a b d i j : ℕ}

variable [Fintype V] {σ τ : Finset (Finset V)}

def Miss (G : SimpleGraph V) (S : Finset V) (σ : Finset (Finset V)) :=
  (switch G σ)ᶜ.IsClique (S : Set V)

lemma Miss.off (v : Miss G S σ) (j : E ∈ edges G S) : ¬ keep G σ E := by
  obtain ⟨x,i,y,k,a,rfl⟩ := edge_rep j
  exact fun b => (v i k a.ne).2 ⟨a,b⟩

lemma Miss.trace (v : Miss G S σ) (h : Thin G) (j : E ∈ edges G S) :
    tag G E ∩ S = E := by
  obtain ⟨x,i,y,k,a,rfl⟩ := edge_rep j
  ext z
  simp only [mem_inter,mem_tag,mem_insert,mem_singleton]
  constructor
  · rintro ⟨e,l⟩
    rcases e with rfl|rfl|⟨c,b⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    exact (mixed h a b c σ False (iff_false_intro (v.off (to_pair i k a)))
      (iff_false_intro (v.off (to_pair k l b))) (iff_false_intro (v.off (to_pair i l c)))).elim
  rintro (rfl|rfl)
  · exact ⟨Or.inl rfl,i⟩
  exact ⟨Or.inr (Or.inl rfl),k⟩

def tags (G : SimpleGraph V) (S : Finset V) := (edges G S).image (tag G)

theorem Miss.distinct (v : Miss G S σ) (h : Thin G) : #(tags G S) = #(edges G S) := by
  unfold tags
  apply card_image_of_injOn
  intro E a F b e
  rw [← v.trace h a,e,v.trace h b]

theorem Miss.agree (v : Miss G S σ) (w : Miss G S τ) (i : T ∈ tags G S) :
    T ∈ σ ↔ T ∈ τ := by
  obtain ⟨E,j,rfl⟩ := mem_image.mp i
  have a := v.off j
  have b := w.off j
  unfold keep at a b
  tauto
#print axioms Miss.trace
#print axioms Miss.distinct
#print axioms Miss.agree
end Bounds667.Square
