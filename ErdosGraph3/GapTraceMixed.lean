import ErdosGraph3.GapTraceNear

/-!
# Two neighbourhoods of different colours

A red and a blue neighbourhood intersect in fewer than
R(m+1,m+1) vertices. We also need both versions with an
endpoint included in the red side of the cut.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

lemma mixed (g : Avoid G S (m+1) (m+1)) (i : x ∈ S) (j : y ∈ S) :
    #(near G S x ∩ near Gᶜ S y) < diag (m+1) := by
  have a : near G S x ∩ near Gᶜ S y ⊆ S := inter_subset_left.trans (filter_subset _ _)
  have b : Avoid G (near G S x ∩ near Gᶜ S y) m m :=
    ⟨g.1.drop a i (fun _ t => (mem_near.mp (mem_inter.mp t).1).2),
     g.2.drop a j (fun _ t => (mem_near.mp (mem_inter.mp t).2).2)⟩
  exact b.small

lemma cross_red (g : Avoid G S (m+1) (m+1)) (i : x ∈ S)
    (j : y ∈ ball G S x) :
    #(ball G (near Gᶜ S x) y) < diag (m+1) := by
  refine lt_of_le_of_lt (card_le_card ?_) (mixed g (mem_ball.mp j).1 i)
  intro z t
  obtain ⟨b,h⟩ := mem_ball.mp t
  obtain ⟨s,l⟩ := mem_near.mp b
  have e : y ≠ z := fun r => (mem_ball.mp j).2 (r ▸ l)
  exact mem_inter.mpr ⟨mem_near.mpr ⟨s,Classical.byContradiction fun a => h ⟨e,a⟩⟩,b⟩

lemma cross_blue (g : Avoid G S (m+1) (m+1)) (i : x ∈ S)
    (j : y ∈ near Gᶜ S x) :
    #(near Gᶜ (ball G S x) y) ≤ diag (m+1) := by
  have r : near Gᶜ (ball G S x) y ⊆ insert x (near G S x ∩ near Gᶜ S y) := by
    intro z t
    obtain ⟨b,h⟩ := mem_near.mp t
    rcases mem_insert.mp (ball_sub G S x b) with e|e
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem (mem_inter.mpr ⟨e,mem_near.mpr ⟨(mem_ball.mp b).1,h⟩⟩)
  exact (card_le_card r).trans ((card_insert_le _ _).trans (mixed g i (mem_near.mp j).1))
#print axioms mixed
#print axioms cross_red
#print axioms cross_blue
end RamseyGaps.Trace
