import ErdosGraph3.ShortCriticalFive
import ErdosGraph3.ChromaTutteCritical

/-!
# An edge lower bound from excess order

For a (k+1)-critical core with at least k+1+r vertices,
where 3r ≤ 2k, the edge count exceeds the clique baseline
by at least kr−r(r+1)/2. Use the separator estimate until
the minimum-degree estimate becomes stronger.
-/

noncomputable section
namespace Bounds87.Short
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T U D A B : Finset V}
  {x y z : V} {k n t r s a b d : ℕ}

open Bounds545.Sparse

lemma mass_count (G : SimpleGraph V) (S : Finset V) : mass G S = edges G S :=
  (G.induce (S : Set V)).edgeFinset_card.trans Nat.card_eq_fintype_card.symm

lemma base (k : ℕ) : 2*(k+1).choose 2 ≤ (k+1)*k := by
  rw [Nat.choose_two_right,add_tsub_cancel_right]
  exact Nat.mul_div_le _ _

theorem lower (h : Critical G S k) (w : k+1+r ≤ #S) (p : 3*r ≤ 2*k) :
    2*(k+1).choose 2+2*k*r ≤ 2*edges G S + r*(r+1) := by
  by_cases a : k+1+2*r ≤ #S
  · have y : #S*k ≤ 2*mass G S := h.core_edges
    rw [mass_count] at y
    nlinarith only [y,base k,Nat.mul_le_mul_right k a,Nat.zero_le (r*(r+1))]
  obtain ⟨t,b⟩ := Nat.exists_eq_add_of_le (by omega : k+1 ≤ #S)
  have v := Separator.near_complete h b
  rw [mass_count,b] at v
  have z := Nat.mul_le_mul_left (t-r) (by omega : r+t+1 ≤ 2*k)
  rw [Nat.sub_mul,Nat.sub_mul] at z
  have f := Nat.mul_le_mul_right (r+t+1) (by omega : r ≤ t)
  have g := Nat.mul_le_mul_right (2*k) (by omega : r ≤ t)
  have l : t*(r+t+1)+r*(2*k) ≤ t*(2*k)+r*(r+t+1) := by omega
  nlinarith only [v,l,base k]

theorem third (h : Critical G S k) (w : k+4 ≤ #S) (p : 5 ≤ k) :
    (k+1).choose 2 + 3*k ≤ edges G S + 6 := by
  have a := lower h (by omega : k+1+3 ≤ #S) (by omega)
  omega

#print axioms mass_count
#print axioms base
#print axioms lower
#print axioms third
end Bounds87.Short
