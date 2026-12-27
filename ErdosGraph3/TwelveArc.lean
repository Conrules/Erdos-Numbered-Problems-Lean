import ErdosGraph3.TwelveCore

/-!
# Counting oriented edges by either endpoint

We use ordered pairs throughout. A colour class has exactly
d choices at every vertex, including when only one endpoint
of an ordered pair is restricted.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} {c : V → V → I} {U : I → Finset V}
variable {d k : ℕ}

variable {A B : Finset V} {f : V → V → Prop}

def arcs (A B : Finset V) (f : V → V → Prop) :=
  {p ∈ A ×ˢ B | f p.1 p.2}

@[simp] theorem in_arcs {x y : V} :
    (x,y) ∈ arcs A B f ↔ x ∈ A ∧ y ∈ B ∧ f x y := by
  simp [arcs,and_assoc]

theorem count_arcs (A B : Finset V) (f : V → V → Prop) :
    #(arcs A B f) = ∑ x ∈ A, #{y ∈ B | f x y} := by
  simp only [arcs,card_eq_sum_ones,sum_filter,sum_product]

theorem swap_arcs (A B : Finset V) (f : V → V → Prop) :
    #(arcs A B f) = #(arcs B A (fun y x => f x y)) := by
  simp only [arcs,card_eq_sum_ones,sum_filter,sum_product]
  rw [sum_comm]

def edge (c : V → V → I) (a : I) (x y : V) : Prop :=
  x ≠ y ∧ c x y = a

variable [Fintype V]

theorem edge_card (hc : Balanced c d) (x : V) (a : I) :
    #{y | edge c a x y} = d := by
  refine Eq.trans ?_ (hc.degree x a)
  apply congrArg Finset.card
  have he (P : V → Prop) (i j : DecidablePred P) :
      @Finset.filter V P i univ = @Finset.filter V P j univ := by
    rw [Subsingleton.elim i j]
  exact he _ _ _

theorem edge_first (hc : Balanced c d) (A : Finset V) (a : I) :
    #(arcs A univ (edge c a)) = #A*d := by
  rw [count_arcs]
  simp [edge_card hc]

theorem edge_last (hc : Balanced c d) (A : Finset V) (a : I) :
    #(arcs univ A (edge c a)) = #A*d := by
  rw [swap_arcs]
  have h : (fun y x => edge c a x y) = edge c a := by
    funext y x
    simp only [edge,hc.symm x y,ne_comm (a := x)]
  rw [h,edge_first hc]

#print axioms edge_first
#print axioms edge_last
end Bounds811.Twelve
