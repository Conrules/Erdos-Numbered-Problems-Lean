import ErdosGraph3.JoinThetaHolder
import ErdosGraph3.ThetaPathWalks
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Counting edges between two specified sets

In a bipartite graph, the rectangle from the first part to
the second counts each edge exactly once. Without any
bipartiteness assumption we can also use the full square,
which contains both orientations.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

def box (G : SimpleGraph V) (A B : Finset V) :=
  (A ×ˢ B).filter fun p => G.Adj p.1 p.2

@[simp] lemma mem_box {p : V × V} :
    p ∈ box G A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := by
  simp [box,and_assoc]

abbrev Parts (G : SimpleGraph V) (A B : Finset V) : Prop :=
  G.IsBipartiteWith (A : Set V) (B : Set V)

theorem box_size [Fintype V] (p : Parts G A B) : #(box G A B) = G.edgeSet.ncard := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  apply card_bij (fun q _ => s(q.1,q.2))
  · intro q h
    rw [mem_edgeFinset,mem_edgeSet]
    exact (mem_box.mp h).2.2
  · intro q h z f e
    rcases Sym2.mk_eq_mk_iff.mp e with r|r
    · exact r
    subst q
    exact (Set.disjoint_left.mp p.disjoint (mem_box.mp h).1 (mem_box.mp f).2.1).elim
  intro z hz
  induction z using Sym2.ind with
  | _ x y =>
    rw [mem_edgeFinset,mem_edgeSet] at hz
    rcases p.mem_of_adj hz with h|h
    · exact ⟨(x,y),mem_box.mpr ⟨h.1,h.2,hz⟩,rfl⟩
    exact ⟨(y,x),mem_box.mpr ⟨h.2,h.1,hz.symm⟩,Sym2.eq_swap⟩

variable {R : Type*} [AddCommMonoid R]

theorem box_rows (G : SimpleGraph V) (A B : Finset V) (f : V → V → R) :
    ∑ p ∈ box G A B, f p.1 p.2 =
      ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then f x y else 0 := by
  rw [box,sum_filter,sum_product]

theorem box_flip (G : SimpleGraph V) (A B : Finset V) (f : V → V → R) :
    ∑ p ∈ box G A B, f p.1 p.2 =
      ∑ p ∈ box G B A, f p.2 p.1 := by
  rw [box_rows,box_rows G B A (fun y x => f x y),sum_comm]
  simp only [adj_comm]

theorem box_total [Fintype V] (G : SimpleGraph V) (f : V → V → R) :
    ∑ p ∈ box G univ univ, f p.1 p.2 =
      ∑ x, ∑ y ∈ ns G x, f x y := by
  simp only [box_rows,ns,sum_filter]

#print axioms box_size
#print axioms box_flip
#print axioms box_total
end Bounds766.Join
