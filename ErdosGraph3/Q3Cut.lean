import ErdosGraph3.Q3Grid

/-!
# A large bipartite cut

Place each new vertex on the side that gives it more crossing edges.
The full square counts each edge twice and the cut counts it once.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

variable {V : Type*} {A B : Finset V} {E F : V → V → Prop} {p q : V × V}

open SimpleGraph
variable {x : V} {G : SimpleGraph V}

lemma insert_left (hx : x ∉ A) (G : SimpleGraph V) (B : Finset V) :
    #(grid G.Adj (insert x A) B) = deg G B x + #(grid G.Adj A B) := by
  rw [grid_rows,grid_rows,sum_insert hx]
  rfl

lemma insert_right (hx : x ∉ B) (G : SimpleGraph V) (A : Finset V) :
    #(grid G.Adj A (insert x B)) = deg G A x + #(grid G.Adj A B) := by
  rw [grid_cols,grid_cols,sum_insert hx]
  have e : col G.Adj A x = near G A x := by
    ext y
    simp only [col,mem_filter,mem_near,G.adj_comm y x]
  rw [e]
  rfl

lemma insert_square (hx : x ∉ A) (G : SimpleGraph V) :
    #(grid G.Adj (insert x A) (insert x A)) = 2 * deg G A x + #(grid G.Adj A A) := by
  have e : near G (insert x A) x = near G A x := by
    ext y
    by_cases a : y = x
    · simp [a]
    · simp [a]
  rw [insert_left hx,insert_right hx,deg,e,deg]
  omega

lemma degree_split (dis : Disjoint A B) (G : SimpleGraph V) (x : V) :
    deg G (A ∪ B) x = deg G A x + deg G B x := by
  simp only [deg,near,filter_union]
  exact card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))

theorem cut (G : SimpleGraph V) (S : Finset V) :
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ #(grid G.Adj S S) ≤ 4 * #(grid G.Adj A B) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp [grid]⟩
  | @insert x S out ih =>
    obtain ⟨A,B,dis,rfl,h⟩ := ih
    obtain ⟨xa,xb⟩ := not_or.mp (mt mem_union.mpr out)
    have d := degree_split dis G x
    rw [insert_square out]
    rcases le_total (deg G A x) (deg G B x) with le | ge
    · refine ⟨insert x A,B,?_,?_,?_⟩
      · exact disjoint_insert_left.mpr ⟨xb,dis⟩
      · ext; simp
      · rw [insert_left xa]
        omega
    · refine ⟨A,insert x B,?_,?_,?_⟩
      · exact disjoint_insert_right.mpr ⟨xa,dis⟩
      · ext; simp
      · rw [insert_right xb]
        omega

#print axioms cut
end Bounds567.Cube
