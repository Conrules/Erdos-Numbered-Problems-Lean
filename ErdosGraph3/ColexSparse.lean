import ErdosGraph3.ColexCommon
import ErdosGraph3.GapTraceNear

/-!
# Only a few vertices can meet many members of a clique

Include the clique itself among the exceptions. For each
other exception, record an r-subset of the clique it sees
in the given colour and apply the common-neighbour bound.
The estimate is uniform over test sets B.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

def cost (n r f : ℕ) := n + n.choose r * (n+2*f).choose f

def rich (C : SimpleGraph W) (B S : Finset W) (r : ℕ) :=
  B.filter fun y => r ≤ #(ball C S y)

theorem Shape.sparse [Fintype V] (g : Shape G n r f) (e : Safe G C)
    (w : C.IsClique (S : Set W)) (s : #S = n) (B : Finset W) :
    #(rich C B S r) ≤ cost n r f := by
  let F := S.powersetCard r
  have l : rich C B S r ⊆ S ∪ F.biUnion (pool C B S) := by
    intro y i
    obtain ⟨b,a⟩ := mem_filter.mp i
    by_cases h : y ∈ S
    · exact mem_union_left _ h
    obtain ⟨Q,q,c⟩ := exists_subset_card_eq a
    have v : Q ⊆ S := q.trans (filter_subset _ _)
    refine mem_union_right _ (mem_biUnion.mpr
      ⟨Q,mem_powersetCard.mpr ⟨v,c⟩,mem_filter.mpr ⟨mem_sdiff.mpr ⟨b,h⟩,?_⟩⟩)
    intro x j
    have m := (mem_ball.mp (q j)).2
    exact (Classical.byContradiction (fun u : ¬C.Adj y x =>
      m ⟨fun z => h (z.symm ▸ v j),u⟩)).symm
  have t : ∀ Q ∈ F, #(pool C B S Q) ≤ (n+2*f).choose f := by
    intro Q i
    obtain ⟨j,k⟩ := mem_powersetCard.mp i
    exact (g.common e w s.ge j k.ge _).le
  refine (card_le_card l).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum t)) _).trans ?_))
  simp only [sum_const,smul_eq_mul,F,card_powersetCard,s,cost,le_refl]

#print axioms Shape.sparse
end Bounds545
