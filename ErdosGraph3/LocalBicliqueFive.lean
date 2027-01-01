import ErdosGraph3.LocalBicliqueHigh

/-!
# When the common-neighbour cap suffices

For p = 2 and p = 3, if no vertex is adjacent to all but at
most one of the others, the handshake lemma finishes the count.
In particular, for triangle-free graphs the five-vertex five-edge
cap is exactly exclusion of K₂,₃.
-/

noncomputable section
namespace Bounds667.Pair
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Square (NoTri)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

theorem small_cap (h : Cap G p) (g : NoTri G) (l : 2 ≤ p) (t : p ≤ 3) :
    Limit G (p+2) (2*p-1) := by
  intro S i
  by_cases v : ∃ x ∈ S, p ≤ deg G S x
  · obtain ⟨x,j,r⟩ := v
    have w := high h g l i j r
    omega
  push Not at v
  have a := sum_le_sum (s := S) (f := deg G S) (g := fun _ => p-1)
    fun x j => (show deg G S x ≤ p-1 by have := v x j;omega)
  rw [handshake,sum_const,smul_eq_mul,i] at a
  obtain rfl|rfl : p = 2 ∨ p = 3 := by omega
  · omega
  omega

theorem five (h : Cap G 3) (g : NoTri G) : Limit G 5 5 :=
  small_cap h g (by decide) le_rfl

theorem five_iff (g : NoTri G) : Limit G 5 5 ↔ Cap G 3 :=
  ⟨fun h => cap_of_limit h (by decide),fun h => five h g⟩
#print axioms small_cap
#print axioms five
#print axioms five_iff
end Bounds667.Pair
