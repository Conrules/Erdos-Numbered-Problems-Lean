import ErdosGraph3.LocalMooreNecessary

/-!
# An upper bound at order fifteen

A low-degree vertex exists by the second moment. The deletion
argument gives an upper bound of 26, attained by Order15.graph.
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

lemma low_degree (h : Limit G 4 3) (a : 5 ≤ #S) (b : #S ≤ d^2) :
    ∃ x ∈ S, deg G S x < d := by
  by_contra! k
  have t := sum_le_sum (s := S) fun x i => Nat.pow_le_pow_left (k x i) 2
  rw [sum_const,smul_eq_mul] at t
  have c := le_trans (Nat.mul_le_mul_left #S b) t
  have u := second h a
  omega

theorem next_order (h : Limit G 4 3) (a : 4 ≤ n) (b : n+1 ≤ d^2)
    (v : Limit G n r) : Limit G (n+1) (r+d-1) := by
  intro S i
  obtain ⟨x,j,l⟩ := low_degree h (S := S) (by omega) (i.trans_le b)
  have t := remove G j
  have u := v _ (by rw [card_erase_of_mem j,i,Nat.add_sub_cancel] : #(S.erase x) = n)
  omega

theorem fifteen (h : Limit G 4 3) : Limit G 15 26 :=
  next_order (d := 4) h (by decide) (by decide) (fourteen h)
#print axioms low_degree
#print axioms next_order
#print axioms fifteen
end Bounds667.Moore
