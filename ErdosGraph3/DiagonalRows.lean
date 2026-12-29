import ErdosGraph3.DiagonalCost

/-!
# The forced four-by-four partition

In a K₃,₃-free graph, three vertices having all their
neighbours in B contribute at most 2|B|+2 incidences.
At thirteen edges this determines the part sizes and
leaves at most one hole per row and per column.
-/

noncomputable section
namespace Bounds766.Diagonal
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open Bounds766.Growth Bounds766.Sampling
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {A B U W : Finset V} {a b c d x y : V}
  {n m k p : ℕ}
variable [Fintype V]

def total (G : SimpleGraph V) (A : Finset V) := ∑ v ∈ A, D G v

lemma side_total (s : Join.Parts G A B) : total G A = G.edgeSet.ncard := by
  unfold total
  simp_rw [degree_eq,isBipartiteWith_sum_degrees_eq_card_edges s]
  rw [← Set.ncard_coe_finset,coe_edgeFinset]

lemma neighbours (s : Join.Parts G A B) (u : x ∈ A) : ns G x ⊆ B :=
  fun _ h => s.mem_of_mem_adj u (mem_ns.mp h)

lemma three_degree (g : No33 G) (q : Apart a b c)
    (u : ns G a ⊆ B) (v : ns G b ⊆ B) (w : ns G c ⊆ B) :
    D G a + D G b + D G c ≤ 2*#B+2 := by
  have t := bounds_pair u v
  have s := card_le_card (union_subset
    (show joint G a b ⊆ B from inter_subset_left.trans u) w)
  have z := card_union_add_card_inter (joint G a b) (ns G c)
  have j := g q
  unfold triple at j
  unfold D at *
  omega

lemma three_rows (s : Join.Parts G A B) (g : No33 G) (z : #U = 3) (u : U ⊆ A) :
    total G U ≤ 2*#B+2 := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := card_eq_three.mp z
  have t := three_degree g (show Apart a b c from ⟨d,e,f⟩)
    (neighbours s (u (by simp))) (neighbours s (u (by simp))) (neighbours s (u (by simp)))
  rwa [total,sum_insert (by simp [d,e]),sum_pair f,← add_assoc]

lemma four_rows (s : Join.Parts G A B) (g : No33 G) (e : G.edgeSet.ncard = 13)
    (h : #A+#B = 8) (w : #A ≤ #B) : #A = 4 := by
  have t : G.edgeSet.ncard ≤ #A*#B := by
    have q := sum_le_sum (s := A) fun _ v => card_le_card (neighbours s v)
    rw [sum_const,smul_eq_mul] at q
    rw [← side_total s]
    exact q
  have r : 3 ≤ #A := by
    by_contra! j
    interval_cases #A <;> simp_all <;> omega
  by_contra ne
  have d := three_rows s g (show #A = 3 by omega) Subset.rfl
  rw [side_total s] at d
  omega

lemma balanced (p : G.IsBipartite) (g : No33 G)
    (e : G.edgeSet.ncard = 13) (size : Fintype.card V = 8) :
    ∃ A B, Join.Parts G A B ∧ #A = 4 ∧ #B = 4 := by
  obtain ⟨A,s⟩ := bipartition p
  have u := (card_add_card_compl A).trans size
  refine ⟨A,Aᶜ,s,?_⟩
  rcases le_total #A #(Aᶜ) with h|h
  · have q := four_rows s g e u h
    omega
  have q := four_rows s.symm g e ((add_comm ..).trans u) h
  omega

theorem row_floor (s : Join.Parts G A B) (g : No33 G) (e : G.edgeSet.ncard = 13)
    (a : #A = 4) (b : #B = 4) (v : x ∈ A) : 3 ≤ D G x := by
  have t := three_rows s g (show #(A.erase x) = 3 by rw [card_erase_of_mem v,a])
    (erase_subset ..)
  have l : D G x + total G (A.erase x) = G.edgeSet.ncard :=
    (add_sum_erase A (D G) v).trans (side_total s)
  omega

#print axioms three_rows
#print axioms balanced
#print axioms row_floor
end Bounds766.Diagonal
