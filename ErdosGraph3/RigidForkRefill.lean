import ErdosGraph3.RigidForkJoin

/-!
# Any two admissible red neighbourhoods leave a blue clique

On the outside graph, take two sets with red clique number
at most n−2, whose complements have blue clique number at
most n−2. Outside their union there must be a blue clique
of size n−2. Otherwise a new blue pair completes a colouring
on R(n,n) vertices avoiding both targets.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {W : Type} {C : SimpleGraph W} {n d k : ℕ}
  {S T U J K X Y Z D P Q : Finset W} {v w x y a b : W}

structure Neighbours (C : SimpleGraph W) (T : Finset W) (n : ℕ) (P : Finset W) : Prop where
  sub : P ⊆ T
  red : Limited C P (n-2)
  blue : Limited Cᶜ (T \ P) (n-2)

theorem State.refill (h : State C S n)
    (p : Neighbours C (S \ low C S n) n P) (q : Neighbours C (S \ low C S n) n Q) :
    ¬ Limited Cᶜ ((S \ low C S n) \ (P ∪ Q)) (n-3) := by
  intro m
  obtain ⟨J,i,s,e⟩ := h.retain
  obtain ⟨d,w⟩ := h.remaining i s
  let F (b : Bool) := J ∪ (if b then P else Q)
  let T := S \ low C S n
  have k (b : Bool) : Limited C (F b) (n-2) := by
    cases b
    · exact h.cross i s e q.sub q.red
    exact h.cross i s e p.sub p.red
  have l (b : Bool) : Limited Cᶜ ((J ∪ T) \ F b) (n-2) := by
    cases b
    · apply q.blue.restrict
      intro x j
      simp only [Finset.mem_sdiff,Finset.mem_union,F,Bool.false_eq_true,if_false,T] at j ⊢
      tauto
    apply p.blue.restrict
    intro x j
    simp only [Finset.mem_sdiff,Finset.mem_union,F,if_true,T] at j ⊢
    tauto
  have a : Limited Cᶜ ((J ∪ T) \ (F true ∪ F false)) (n-3) := by
    apply m.restrict
    intro x j
    simp only [Finset.mem_sdiff,Finset.mem_union,F,Bool.false_eq_true,if_false,if_true,T] at j ⊢
    tauto
  have b := h.big
  have t : Avoid (adjoin C F) ((J ∪ T).disjSum univ) (n-1) (n-1) :=
    ⟨red_limit (by omega) d.1 k,blue_limit (by omega) d.2 l a⟩
  have u := t.small
  rw [card_disjSum,card_univ,Fintype.card_bool,Nat.sub_add_cancel (by omega : 1 ≤ n)] at u
  exact (show #(J ∪ T)+2 = R n n from w).not_lt u

theorem State.common (h : State C S n)
    (p : Neighbours C (S \ low C S n) n P) (q : Neighbours C (S \ low C S n) n Q) :
    ∃ B ⊆ (S \ low C S n) \ (P ∪ Q), Cᶜ.IsClique (B : Set W) ∧ #B = n-2 := by
  have := h.big
  simpa only [show n-3+1 = n-2 by omega] using block (h.refill p q)

#print axioms State.refill
#print axioms State.common
end Bounds545.Rigid
