import ErdosGraph3.ChromaRamseyCore

/-!
# Closed neighbourhoods in a finite vertex set

The integer D controls closed degrees. The argument
will compare an order near rD with the cost of covering
the graph by the neighbourhoods of independent vertices.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

def ball (G : SimpleGraph V) (S : Finset V) (x : V) :=
  S.filter fun y => y = x ∨ G.Adj x y

lemma mem_ball : y ∈ ball G S x ↔ y ∈ S ∧ (y = x ∨ G.Adj x y) := mem_filter

lemma own (G : SimpleGraph V) (i : x ∈ S) : x ∈ ball G S x :=
  mem_ball.mpr ⟨i,Or.inl rfl⟩

lemma ball_card (G : SimpleGraph V) (i : x ∈ S) :
    #(ball G S x) = #(S.filter (G.Adj x)) + 1 := by
  have e : ball G S x = insert x (S.filter (G.Adj x)) := by
    ext y
    rw [mem_ball,mem_insert,mem_filter]
    by_cases h : y = x <;> simp [h,i]
  rw [e,card_insert_of_notMem (fun j => G.irrefl (mem_filter.mp j).2)]

def Low (G : SimpleGraph V) (S : Finset V) (D : ℕ) :=
  ∀ x ∈ S, #(ball G S x) ≤ D

lemma Low.sub (l : Low G S D) (e : T ⊆ S) : Low G T D := by
  intro x i
  exact (card_le_card (filter_subset_filter _ e)).trans (l x (e i))

def cover (G : SimpleGraph V) (S T : Finset V) := T.biUnion (ball G S)

lemma mem_cover : y ∈ cover G S T ↔ ∃ x ∈ T, y ∈ ball G S x := mem_biUnion

lemma self (G : SimpleGraph V) (i : T ⊆ S) : T ⊆ cover G S T :=
  fun x j => mem_cover.mpr ⟨x,j,own G (i j)⟩

lemma Low.cover_le (l : Low G S D) (e : T ⊆ S) :
    #(cover G S T) ≤ #T*D := by
  apply card_biUnion_le.trans
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := T) fun x i => l x (e i)

#print axioms ball_card
#print axioms Low.sub
#print axioms Low.cover_le
end Bounds87.Stable
