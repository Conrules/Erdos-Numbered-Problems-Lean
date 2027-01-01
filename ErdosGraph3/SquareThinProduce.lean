import ErdosGraph3.SquareThinSelection

/-!
# Triangle removal while controlling independence

Use the bounded-book weights on the original graph within an
independent set in the thinned graph. The output is a spanning
subgraph with no triangles or four-cycles.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w u : V} {n N m k p q r t a b d i j : ℕ}

open Bounds159.Weight (f order)

lemma edge_book (h : Thin G) (S : Finset V) : Bounds159.Weight.Book G S 2 := by
  intro x _ y _ e
  apply Nat.lt_succ_of_le
  refine card_le_one.mpr fun a i b j => ?_
  obtain ⟨u,v⟩ := mem_inter.mp i
  obtain ⟨r,t⟩ := mem_inter.mp j
  exact h e.ne (mem_near.mp u).2 (mem_near.mp v).2 (mem_near.mp r).2 (mem_near.mp t).2

variable [Fintype V]

lemma sparse_weight (h : Thin G) (g : Limited Gᶜ univ k) (a : 1 ≤ b)
    (e : #(edges G S) ≤ b*#S) : #S * f 2 (2*b) ≤ (k:ℝ) := by
  refine order (edge_book h S) (g.restrict (subset_univ _)) (by omega) ?_
  rw [handshake]
  exact (Nat.mul_le_mul_left 2 e).trans_eq (by ring)

theorem thinning (h : Thin G) (g : Limited Gᶜ univ k) (a : 1 ≤ b)
    (l : Fintype.card V ≤ 2^b) (t : (k:ℝ) < m * f 2 (2*b)) :
    ∃ J : SimpleGraph V, J ≤ G ∧ Thin J ∧ NoTri J ∧ Jᶜ.CliqueFree m := by
  obtain ⟨σ,r⟩ := choose_size h m l
  refine ⟨switch G σ,fun _ _ e => e.1,thin_switch h σ,no_triangle h σ,?_⟩
  intro S e
  have w := sparse_weight (S := S) h g a (by rw [e.card_eq];exact r S e.card_eq e.isClique)
  rw [e.card_eq] at w
  exact w.not_gt t
#print axioms edge_book
#print axioms sparse_weight
#print axioms thinning
end Bounds667.Square
