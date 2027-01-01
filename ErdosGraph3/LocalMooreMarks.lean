import ErdosGraph3.LocalMooreSecant

/-!
# Counting neighbours in a distinguished set

A lower degree bound of three, strengthened to four on A,
contributes both the degree and the number of neighbours in A
to a lower bound on the number of walks.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

lemma mark_sum (a : A ⊆ S) (f : V → ℕ) :
    (∑ x ∈ S, if x ∈ A then f x else 0) = ∑ x ∈ A, f x := by
  rw [← sum_filter,show S.filter (· ∈ A) = A by
    ext y;exact mem_filter.trans (and_iff_right_of_imp fun w => a w)]

lemma swap (G : SimpleGraph V) (S A : Finset V) :
    (∑ x ∈ S, deg G A x) = ∑ y ∈ A, deg G S y := by
  simpa only [sum_const,smul_eq_mul,mul_one,deg] using
    reverse G S A (fun _ _ => 1)

lemma restricted_lower (G : SimpleGraph V) (S A : Finset V) (x : V) (v : A ⊆ S)
    (h : ∀ y ∈ S, 3 + (if y ∈ A then 1 else 0) ≤ deg G S y) :
    3 * deg G S x + deg G A x ≤ row G S S x := by
  have w : (near G S x).filter (· ∈ A) = near G A x := by
    ext z
    simp only [mem_filter,mem_near]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun u => ⟨⟨v u.1,u.2⟩,u.1⟩⟩
  have b := sum_le_sum (s := near G S x) fun y i => h y (mem_near.mp i).1
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 3,← sum_filter,w,
    sum_const,smul_eq_mul,mul_one] at b
  exact b

lemma degree_le_of_subset (G : SimpleGraph V) (a : A ⊆ S) (x : V) :
    deg G A x ≤ deg G S x := card_le_card (show near G A x ⊆ near G S x from
      fun _ i => mem_near.mpr ⟨a (mem_near.mp i).1,(mem_near.mp i).2⟩)
#print axioms mark_sum
#print axioms swap
#print axioms restricted_lower
#print axioms degree_le_of_subset
end Bounds667.Moore
