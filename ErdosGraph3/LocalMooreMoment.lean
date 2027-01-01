import ErdosGraph3.LocalMooreIsolation

/-!
# Full and restricted degree moments

The Moore bound on the second moment remains true under the
four-vertex cap starting at order five. With both endpoints
restricted to A, adjacent endpoint pairs are subtracted.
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

lemma thin (h : Limit G 4 3) : Thin G := by
  intro x y a b e j l u v
  have d : #(near G {a,b} x ∩ near G {a,b} y) < 2 := h.pair (p := 2) (by decide) e
  apply card_le_one.mp (Nat.le_of_lt_succ d)
  · exact mem_inter.mpr ⟨mem_near.mpr ⟨by simp,j⟩,mem_near.mpr ⟨by simp,l⟩⟩
  exact mem_inter.mpr ⟨mem_near.mpr ⟨by simp,u⟩,mem_near.mpr ⟨by simp,v⟩⟩

theorem full_row (h : Limit G 4 3) (a : 5 ≤ #S) (i : x ∈ S) :
    row G S S x + 1 ≤ #S := by
  by_cases t : Clear G S x
  · have u := row_bound (thin h) t le_rfl i
    omega
  have u := triangle_row h t
  omega

theorem second (h : Limit G 4 3) (a : 5 ≤ #S) :
    (∑ x ∈ S, (deg G S x)^2) + #S ≤ #S * #S := by
  have s := sum_le_sum (s := S) fun _ i => full_row h a i
  rwa [sum_add_distrib,moment,sum_const,smul_eq_mul,mul_one,sum_const,smul_eq_mul] at s

theorem restricted (h : Limit G 4 3) (a : A ⊆ S)
    (v : ∀ x ∈ A, Clear G S x) :
    (∑ y ∈ S, (deg G A y)^2) + #A + (∑ x ∈ A, deg G A x) ≤
      (∑ x ∈ A, deg G S x) + #A * #A := by
  have s := sum_le_sum (s := A) fun x i => row_bound (thin h) (v x i) a i
  rwa [sum_add_distrib,sum_add_distrib,sum_add_distrib,moment,sum_const,smul_eq_mul,
    mul_one,sum_const,smul_eq_mul] at s
#print axioms thin
#print axioms full_row
#print axioms second
#print axioms restricted
end Bounds667.Moore
