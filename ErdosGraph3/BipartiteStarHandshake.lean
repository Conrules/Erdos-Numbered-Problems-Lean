import ErdosGraph3.BipartiteStarCover

/-!
# The parity obstruction to tight star avoidance

At kt+1 every colour would be t-regular. An odd regular
degree on an odd order is ruled out by the degree sum.
-/

noncomputable section
namespace Bounds558.Star
open Finset SimpleGraph Real
open scoped Classical

open Moment (R forced ceiling)
variable {V I : Type} {n k s m t u d : ℕ}
  {C : Fin k → V → V → Prop}


theorem maxDegree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : ¬ completeBipartiteGraph (Fin 1) (Fin (t+1)) ⊑ G) (x : V) :
    G.degree x ≤ t := by
  by_contra! a
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (t+1)) ≤ Fintype.card (G.neighborFinset x) by
      rw [Fintype.card_coe, G.card_neighborFinset_eq_degree,Fintype.card_fin];exact a)
  apply h
  exact Moment.contain ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
    (e.trans (Function.Embedding.subtype (· ∈ G.neighborFinset x)))
    (fun _ j => (G.mem_neighborFinset _ _).mp (e j).property)

theorem saturation (D : TopEdgeLabeling (Fin (k*t+1)) (Fin k))
    (h : ∀ i, ¬ completeBipartiteGraph (Fin 1) (Fin (t+1)) ⊑ D.labelGraph i)
    (i : Fin k) (x : Fin (k*t+1)) : (D.labelGraph i).degree x = t := by
  have q (j : Fin k) := maxDegree (h j) x
  refine le_antisymm (q _) (le_of_not_gt fun w => ?_)
  have f := sum_lt_sum (s:=univ) (f:=fun j => (D.labelGraph j).degree x)
    (g:=fun _ => t) (fun j _ => q j) ⟨i,mem_univ _,w⟩
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at f
  have g := Extremal.labels_at D x
  omega

theorem parity (a : 1 ≤ k) (e : Even k) (b : Odd t) :
    Forces k 1 (t+1) (k*t+1) := by
  intro D
  by_contra g
  have h := not_exists.mp g
  let i : Fin k := ⟨0,a⟩
  have s := (D.labelGraph i).sum_degrees_eq_twice_card_edges
  simp_rw [saturation D h i] at s
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at s
  have odd : Odd ((k*t+1)*t) := (e.mul_right t).add_one.mul b
  obtain ⟨_,e⟩ := odd
  omega

#print axioms maxDegree
#print axioms saturation
#print axioms parity
end Bounds558.Star
