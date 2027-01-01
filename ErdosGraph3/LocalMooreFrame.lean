import ErdosGraph3.LocalMooreMarks

/-!
# What a first violation at order 13 or 14 would look like

Deleting a vertex rules out degrees below three. Counting
walks from a vertex then rules out degrees above four.
Distinguish the vertices of degree four.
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

structure Frame (G : SimpleGraph V) (S : Finset V) (n : ℕ) : Prop where
  cap : Limit G 4 3
  size : #S = n
  low : 13 ≤ n
  upper : n ≤ 14
  large : 2*n ≤ #(edges G S)+4
  min : ∀ x ∈ S, 3 ≤ deg G S x

lemma build (h : Limit G 4 3) (a : 13 ≤ n) (u : n ≤ 14) (i : #S = n)
    (b : Limit G (n-1) (2*(n-1)-5)) (q : 2*n-5 < #(edges G S)) : Frame G S n := by
  refine ⟨h,i,a,u,by omega,?_⟩
  intro x j
  have v := remove G j
  have e := b (S.erase x) (by rw [card_erase_of_mem j,i])
  omega

def high (G : SimpleGraph V) (S : Finset V) := S.filter fun x => deg G S x = 4

lemma high_sub (G : SimpleGraph V) (S : Finset V) : high G S ⊆ S := filter_subset _ _

lemma high_def : x ∈ high G S ↔ x ∈ S ∧ deg G S x = 4 := mem_filter

lemma Frame.clear (f : Frame G S n) (i : x ∈ S) : Clear G S x :=
  clear_of_degree f.cap (f.min _ i)

lemma Frame.walks (f : Frame G S n) (i : x ∈ S) : row G S S x + 1 ≤ n :=
  (full_row f.cap (f.size.symm ▸ (show 5 ≤ n from le_trans (by decide) f.low)) i).trans_eq f.size

lemma Frame.max (f : Frame G S n) (i : x ∈ S) : deg G S x ≤ 4 := by
  have v := sum_le_sum (s := near G S x) fun y j => f.min y (mem_near.mp j).1
  rw [sum_const,smul_eq_mul] at v
  have a := f.walks i
  have t := f.upper
  unfold row at a
  unfold deg at a v ⊢
  omega

lemma Frame.degree (f : Frame G S n) (i : x ∈ S) :
    deg G S x = 3 + (if x ∈ high G S then 1 else 0) := by
  simp only [high_def,i,true_and]
  have a := f.min _ i
  have b := f.max i
  split <;> omega
#print axioms build
#print axioms Frame.clear
#print axioms Frame.walks
#print axioms Frame.max
#print axioms Frame.degree
end Bounds667.Moore
