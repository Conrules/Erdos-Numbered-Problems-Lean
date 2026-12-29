import ErdosGraph3.SevenCubePattern

/-!
# Counting edges with a prescribed set of possible loops

Each vertex has an injective list of potential neighbours.
If an entry is the vertex itself, charge it to an exceptional
set S. This keeps the loop error small for polarity graphs.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {π : V → W}

variable [Fintype V] [Fintype W]

theorem supply (S : Finset V) (f : V → W → V) (inj : ∀ x, Function.Injective (f x))
    (h : ∀ x w, G.Adj x (f x w) ∨ (x ∈ S ∧ f x w = x)) :
    Fintype.card V * Fintype.card W ≤ 2*G.edgeSet.ncard + #S := by
  have l (x : V) : Fintype.card W ≤ D G x + if x ∈ S then 1 else 0 := by
    have q := card_image_of_injective univ (inj x)
    rw [card_univ] at q
    rw [← q]
    split
    next hx =>
      refine (card_le_card (t := insert x (ns G x)) ?_).trans (card_insert_le ..)
      intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact mem_insert.mpr (or_iff_not_imp_right.mpr fun n =>
        ((h x a).resolve_left (fun e => n (mem_ns.mpr e))).2)
    next hx =>
      rw [add_zero]
      apply card_le_card
      intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact mem_ns.mpr ((h x a).resolve_right (fun e => hx e.1))
  have t := sum_le_sum (s := univ) fun x _ => l x
  rw [sum_const,smul_eq_mul,card_univ,sum_add_distrib,total_degree,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one] at t
  exact t

theorem supply_one (f : V → W → V) (inj : ∀ x, Function.Injective (f x))
    (h : ∀ x w, G.Adj x (f x w) ∨ f x w = x) :
    Fintype.card V * (Fintype.card W - 1) ≤ 2*G.edgeSet.ncard := by
  have t := supply (G := G) univ f inj (fun x w => (h x w).imp_right fun e => ⟨mem_univ _,e⟩)
  rw [card_univ] at t
  rw [Nat.mul_sub,mul_one]
  omega

#print axioms supply
#print axioms supply_one
end Bounds766.Seven
