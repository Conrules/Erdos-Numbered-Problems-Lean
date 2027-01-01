import ErdosGraph3.LocalDensityCaps

/-!
# Greedy bounds on a graph and its neighbourhoods

A graph with maximum degree below p has an independent set
of size at least |S|/p. A bound on triangles per edge sets
up the same argument inside each neighbourhood.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open Bounds544.Shearer (deg deg_add)
open Bounds159.Weight (Book)

lemma greedy (g : Limited Gᶜ S k) (c : ∀ x ∈ S, deg G S x < p) :
    #S ≤ k*p := by
  induction k generalizing S with
  | zero => simp [g.empty]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with h|⟨x,i⟩
    · simp [h]
    have b := c x i
    have a : near Gᶜ S x ⊆ S := fun _ j => (mem_near.mp j).1
    have j : deg Gᶜ S x ≤ k*p :=
      ih (g.drop a i fun _ t => (mem_near.mp t).2) fun y t =>
        lt_of_le_of_lt (card_le_card (show near G (near Gᶜ S x) y ⊆ near G S y from
          fun _ w => mem_near.mpr ⟨a (mem_near.mp w).1,(mem_near.mp w).2⟩)) (c y (a t))
    rw [Nat.succ_mul]
    have t := deg_add G i
    omega

lemma book_degree (h : Book G S p) (g : Limited Gᶜ S k) (i : x ∈ S) :
    deg G S x ≤ k*p := by
  apply greedy (g.restrict (show near G S x ⊆ S from filter_subset _ _))
  intro y t
  obtain ⟨j,e⟩ := mem_near.mp t
  have a : near G (near G S x) y = near G S x ∩ near G S y := by
    ext z
    simp only [mem_near,mem_inter]
    tauto
  rw [deg,a]
  exact h i j e

lemma book_size (h : Book G S p) (g : Limited Gᶜ S k) :
    #S ≤ k*(k*p+1) :=
  greedy g fun _ i => Nat.lt_succ_of_le (book_degree h g i)
#print axioms greedy
#print axioms book_degree
#print axioms book_size
end Bounds667
