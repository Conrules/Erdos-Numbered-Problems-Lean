import ErdosGraph3.ColexBase
import ErdosGraph3.ChromaRamseyEdges
import ErdosGraph3.BipartiteCount

/-!
# Counting attachment vertices by the edge deficit

For any set of vertices, count the edges outside the
induced subgraph with multiplicity two. Each crossing
edge is counted once at each end.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open Bounds558.Extremal
variable [Fintype V] [DecidableRel G.Adj]

lemma inside (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ x ∈ A, hit G A x = 2*(G.induce (A : Set V)).edgeSet.ncard := by
  have i : #(G.induce (A : Set V)).edgeFinset =
      (G.induce (A : Set V)).edgeSet.ncard :=
    (G.induce (A : Set V)).edgeFinset_card.trans Nat.card_eq_fintype_card.symm
  rw [←i,←sum_degrees_eq_twice_card_edges,←sum_attach]
  refine sum_congr (by ext; simp) fun x _ => ?_
  rw [←card_neighborFinset_eq_degree (G := G.induce (A : Set V)),
    ←card_map (f := Function.Embedding.subtype (· ∈ (A : Set V)))]
  unfold hit
  congr 1
  ext y
  rw [mem_inter,mem_neighborFinset,Finset.mem_map]
  constructor
  · rintro ⟨e,p⟩
    exact ⟨⟨y,p⟩,by rw [mem_neighborFinset];exact e,rfl⟩
  rintro ⟨v,i,rfl⟩
  exact ⟨by rw [mem_neighborFinset] at i; exact i,v.property⟩

lemma budget (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    2*G.edgeSet.ncard = 2*(G.induce (A : Set V)).edgeSet.ncard +
      (∑ x ∈ A, hit G Aᶜ x) + ∑ x ∈ Aᶜ, G.degree x := by
  have v : #G.edgeFinset = G.edgeSet.ncard :=
    G.edgeFinset_card.trans Nat.card_eq_fintype_card.symm
  rw [←v,←sum_degrees_eq_twice_card_edges,←sum_add_sum_compl A,
    ←inside,←sum_add_distrib]
  simp_rw [hit_compl]

lemma outside (h : G.edgeSet.ncard ≤ (G.induce (A : Set V)).edgeSet.ncard+t)
    (u : ∀ x, 0 < G.degree x) :
    (∑ x ∈ A, hit G Aᶜ x) ≤ t ∧ #Aᶜ + (∑ x ∈ A, hit G Aᶜ x) ≤ 2*t := by
  have v : ∑ x ∈ A, hit G Aᶜ x ≤ ∑ x ∈ Aᶜ, G.degree x := by
    rw [hit_swap]
    refine sum_le_sum fun x _ => ?_
    rw [←card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  have w : #Aᶜ ≤ ∑ x ∈ Aᶜ, G.degree x := by
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (sum_le_sum (s := Aᶜ) (f := fun _ => (1:ℕ)) (fun x _ => show 1 ≤ G.degree x from u x))
  have := budget G A
  omega

#print axioms inside
#print axioms budget
#print axioms outside
end Bounds545
