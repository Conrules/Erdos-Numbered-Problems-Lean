import ErdosGraph3.ColexSparse

/-!
# Uniform incidence bounds for clique blocks

A block of size k has at most d incidences per test vertex
on average apart from a fixed allowance k z. Removing a
vertex from each block in an extension argument costs at
most a factor two in the allowance.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

def Light (C : SimpleGraph W) (S : Finset W) (k d z : ℕ) :=
  ∀ T ⊆ S, C.IsClique (T : Set W) → #T = k →
    ∀ B : Finset W, ∑ x ∈ T, #(ball C B x) ≤ d*#B + k*z

lemma incidence (h : #(rich C B T r) ≤ z) :
    ∑ x ∈ T, #(ball C B x) ≤ (r-1)*#B + #T*z := by
  rw [total]
  have a (x : W) (_ : x ∈ B) : #(ball C T x) ≤
      (r-1) + if r ≤ #(ball C T x) then #T else 0 := by
    split
    · exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
    omega
  refine (sum_le_sum a).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_comm #B,mul_comm _ #T]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

variable [Fintype V]

lemma Shape.light (g : Shape G n r f) (e : Safe G C) (S : Finset W) :
    Light C S n (r-1) (cost n r f) := by
  intro T _ w t B
  have v := incidence (g.sparse e w t B)
  rwa [t] at v

lemma Shape.link (g : Shape G (k+2) r f) (e : Safe G C) (S : Finset W) (x : W) :
    Light C (near C S x) (k+1) (r-1) (2*cost (k+2) r f) := by
  intro T u w t B
  have a : x ∉ T := fun i => C.irrefl (mem_near.mp (u i)).2
  have l : C.IsClique (↑(insert x T) : Set W) := by
    rw [coe_insert]
    exact w.insert fun _ j _ => (mem_near.mp (u j)).2
  have v := g.light e _ _ (Subset.rfl) l (by rw [card_insert_of_notMem a,t]) B
  rw [sum_insert a] at v
  refine (Nat.le_add_left _ _).trans (v.trans (Nat.add_le_add_left ?_ _))
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms incidence
#print axioms Shape.light
#print axioms Shape.link
end Bounds545
