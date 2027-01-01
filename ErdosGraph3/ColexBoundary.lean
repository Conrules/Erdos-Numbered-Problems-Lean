import ErdosGraph3.ColexOutside
import ErdosGraph3.ColexThird

/-!
# From an edge budget to a cut with small boundary

A cut leaving at most t edges outside the core has at
most t incident vertices on the inside. With no isolated
vertices, there are at most 2t vertices on the outside.
In particular this works for any extension of a clique.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

open Bounds558.Extremal
variable [Fintype V] [DecidableRel G.Adj]

def border (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  A.filter fun x => 0 < hit G Aᶜ x

lemma border_le (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    #(border G A) ≤ ∑ x ∈ A, hit G Aᶜ x := by
  rw [border,card_filter]
  refine sum_le_sum fun x _ => ?_
  split <;> omega

theorem shape_of_cost (h : G.edgeSet.ncard ≤ (G.induce (A : Set V)).edgeSet.ncard+t)
    (u : ∀ x, 0 < G.degree x) (w : #A ≤ n) : Shape G n t (2*t) := by
  obtain ⟨v,z⟩ := outside h u
  have s : univ \ A = Aᶜ := by ext;simp
  refine ⟨A,border G A,filter_subset _ _,w,(border_le G A).trans v,
    by rw [s];omega,?_⟩
  intro x i y j e
  refine mem_filter.mpr ⟨i,card_pos.mpr ⟨y,mem_inter.mpr ?_⟩⟩
  exact ⟨by rw [mem_neighborFinset];exact e,mem_compl.mpr j⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma inside_clique (c : G.IsClique (A : Set V)) (w : #A = n) :
    (G.induce (A : Set V)).edgeSet.ncard = n.choose 2 := by
  rw [G.induce_eq_top.mpr c]
  have i : #(⊤ : SimpleGraph (A : Set V)).edgeFinset =
      (⊤ : SimpleGraph (A : Set V)).edgeSet.ncard :=
    (⊤ : SimpleGraph (A : Set V)).edgeFinset_card.trans Nat.card_eq_fintype_card.symm
  rw [←i,card_edgeFinset_top_eq_card_choose_two]
  simp [w]

theorem shape_of_clique (c : G.IsClique (A : Set V)) (w : #A = n)
    (h : G.edgeSet.ncard ≤ n.choose 2+t) (u : ∀ x, 0 < G.degree x) :
    Shape G n t (2*t) :=
  shape_of_cost (by rw [inside_clique c w];exact h) u w.le

#print axioms border_le
#print axioms shape_of_cost
#print axioms inside_clique
#print axioms shape_of_clique
end Bounds545
