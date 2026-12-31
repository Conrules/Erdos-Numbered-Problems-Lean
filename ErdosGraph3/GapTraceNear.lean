import ErdosGraph3.GapTraceMaximum

/-!
# Open and closed neighbourhoods

For a colouring avoiding a red (m+2)-clique and a blue
(m+1)-clique, the red neighbourhood of any vertex avoids
both cliques of size m+1.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

def near (G : SimpleGraph V) (S : Finset V) (x : V) := S.filter (G.Adj x)

lemma mem_near : y ∈ near G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

lemma mem_ball : y ∈ ball G S x ↔ y ∈ S ∧ ¬Gᶜ.Adj x y := mem_filter

lemma ball_sub (G : SimpleGraph V) (S : Finset V) (x : V) :
    ball G S x ⊆ insert x (near G S x) := by
  intro y i
  obtain ⟨j,h⟩ := mem_ball.mp i
  rcases eq_or_ne y x with rfl|e
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_near.mpr ⟨j,Classical.byContradiction fun b => h ⟨e.symm,b⟩⟩)

lemma ball_le (G : SimpleGraph V) (S : Finset V) (x : V) :
    #(ball G S x) ≤ #(near G S x)+1 :=
  (card_le_card (ball_sub G S x)).trans (card_insert_le _ _)

lemma complement (G : SimpleGraph V) (S : Finset V) (x : V) :
    #(ball G S x) + #(near Gᶜ S x) = #S := by
  have e : near Gᶜ S x = S.filter (Gᶜ.Adj x) := by
    ext y
    rw [mem_near,mem_filter]
  rw [add_comm,e]
  exact card_filter_add_card_filter_not _

lemma near_sub (G : SimpleGraph V) (S : Finset V) (x : V) :
    near G S x ⊆ ball G S x := by
  intro y i
  obtain ⟨j,h⟩ := mem_near.mp i
  exact mem_ball.mpr ⟨j,fun e => e.2 h⟩

lemma offdiag_ball (g : Avoid G S (m+1) m) (i : x ∈ S) :
    #(ball G S x) ≤ diag (m+1) := by
  have h : Avoid G (near G S x) m m :=
    ⟨g.1.drop (filter_subset _ _) i (fun _ j => (mem_near.mp j).2),
     g.2.restrict (filter_subset _ _)⟩
  exact (ball_le _ _ _).trans h.small
#print axioms ball_le
#print axioms complement
#print axioms offdiag_ball
end RamseyGaps.Trace
