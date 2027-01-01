import ErdosGraph3.LocalMooreWalk

/-!
# The row bound at a vertex outside all triangles

Different paths of length two with this initial vertex cannot
have the same endpoint. None can end at a neighbour.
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

def Clear (G : SimpleGraph V) (S : Finset V) (x : V) :=
  ∀ ⦃y⦄, y ∈ near G S x → ∀ ⦃z⦄, z ∈ near G S x → ¬G.Adj y z

lemma Clear.zero (g : Clear G S x) (j : y ∈ near G S x) : common G S x y = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro z i
  have w := mem_inter.mp i
  exact g j w.1 (mem_near.mp w.2).2

lemma common_le (h : Thin G) (e : x ≠ y) : common G S x y ≤ 1 := by
  refine card_le_one.mpr fun z u w v => ?_
  obtain ⟨a,b⟩ := mem_inter.mp u
  obtain ⟨c,d⟩ := mem_inter.mp v
  exact h e (mem_near.mp a).2 (mem_near.mp b).2 (mem_near.mp c).2 (mem_near.mp d).2

theorem row_bound (h : Thin G) (g : Clear G S x) (a : A ⊆ S) (i : x ∈ A) :
    row G S A x + 1 + deg G A x ≤ deg G S x + #A := by
  have v (y : V) (j : y ∈ A.erase x) :
      common G S x y + (if G.Adj x y then 1 else 0) ≤ 1 := by
    obtain ⟨b,c⟩ := mem_erase.mp j
    split
    · rename_i e
      rw [g.zero (mem_near.mpr ⟨a c,e⟩)]
    rw [add_zero]
    exact common_le h b.symm
  have l := sum_le_sum v
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at l
  have d : deg G A x = ∑ y ∈ A.erase x, if G.Adj x y then 1 else 0 := by
    rw [deg,near,card_filter,← add_sum_erase _ _ i,if_neg (G.loopless.irrefl x),zero_add]
  have t : common G S x x = deg G S x := by rw [common,inter_self]
  rw [via_common,← add_sum_erase _ (common G S x) i,t,d]
  have f := card_erase_add_one i
  omega
#print axioms Clear.zero
#print axioms common_le
#print axioms row_bound
end Bounds667.Moore
