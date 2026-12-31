import ErdosGraph3.SquaresSum
import ErdosGraph3.ForcingSwap

/-!
# A regular bipartite graph of degree one below half the order

A bipartition of a positive regular graph is balanced.
When the degree is one below half the order, exactly one
vertex is missing from the opposite neighbourhood of
each vertex. This is the usual crown graph.
-/

noncomputable section
namespace Bounds766.Crown
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {n k l a d : ℕ} {H J K : SimpleGraph (Fin k)} {A : Finset (Fin k)}
  {x y z u v w i j : Fin k}

lemma regular (h : 2*H.edgeSet.ncard = k*d) (b : ∀ x, d ≤ D H x) :
    ∀ x, D H x = d := by
  intro x
  apply le_antisymm _ (b x)
  by_contra! r
  have v := sum_lt_sum (s := univ) (fun y _ => b y) ⟨x,mem_univ x,r⟩
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,total_degree,h] at v
  exact lt_irrefl _ v

lemma balanced (h : H ≤ across A) (r : ∀ x, D H x = d) :
    H.edgeSet.ncard = #A*d := by
  have b : H.IsBipartiteWith ↑A ↑(Aᶜ) :=
    ⟨(across_bipartite A).disjoint,fun _ _ e => (across_bipartite A).mem_of_adj (h e)⟩
  rw [edges,← isBipartiteWith_sum_degrees_eq_card_edges (s := A) (t := Aᶜ) b]
  simp only [← degree_eq,r,sum_const,smul_eq_mul]

structure Near (H : SimpleGraph (Fin k)) (A : Finset (Fin k)) : Prop where
  sub : H ≤ across A
  gap : ∀ x, D H x + 1 = D (across A) x

lemma assemble (p : 0 < d) (s : k = 2*(d+1)) (cost : H.edgeSet.ncard = (d+1)*d)
    (h : H ≤ across A) (b : ∀ x, d ≤ D H x) : Near H A := by
  have r := regular (show 2*H.edgeSet.ncard = k*d by rw [cost,s]; ring) b
  have a : #A = d+1 := Nat.eq_of_mul_eq_mul_right p ((balanced h r).symm.trans cost)
  have c : #(Aᶜ) = d+1 := by have := across_total A; omega
  refine ⟨h,fun x => ?_⟩
  rw [r,degree_eq]
  by_cases u : x ∈ A
  · rw [across_degree u,c]
  rw [← degree_eq,show D (across A) x = #A by
    unfold D
    congr 1
    ext y
    simp [across,u],a]

lemma Near.missing_unique (h : Near H A) (x : Fin k) :
    ∃! y, (across A).Adj x y ∧ ¬ H.Adj x y := by
  have s : ns H x ⊆ ns (across A) x := fun _ p => mem_ns.mpr (h.sub (mem_ns.mp p))
  have c : #(ns (across A) x \ ns H x) = 1 := by
    rw [card_sdiff_of_subset s]
    have t := h.gap x
    unfold D at t
    omega
  obtain ⟨y,hy⟩ := card_eq_one.mp c
  have eq (z : Fin k) : ((across A).Adj x z ∧ ¬ H.Adj x z) ↔ z = y := by
    rw [← mem_ns,← mem_ns,← mem_sdiff,hy,mem_singleton]
  exact ⟨y,(eq y).mpr rfl,fun z hz => (eq z).mp hz⟩

#print axioms regular
#print axioms assemble
#print axioms Near.missing_unique
end Bounds766.Crown
