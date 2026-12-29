import ErdosGraph3.BipartiteCountHosts

/-!
# From the star checks to two common exponents

The estimates apply simultaneously to forcing some graph
and to minimizing over a single fixed pattern.
-/

noncomputable section
namespace Bounds766.Count
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown Bounds766.Growth
open scoped Classical

open Filter
variable {k l m : ℕ}

theorem erdos_766_pair_of_check (p : Check 1 1 k m)
    (hk : 4 ≤ k) (lo : m ≤ l) (hi : l ≤ 2*(k-2)) : Both k l (3/2) := by
  have sz : 1+1+(k-3+1) = k := by omega
  have fit : l ≤ (1+1)*(k-3+1) := by omega
  have h := sandwich (a := fun n => forcingNumber n k l) (b := fun n => fixed n k l)
    (C := 32768) (D := max 1 (k-3)) (u := 3) (v := 2) (by decide)
    (by
      filter_upwards [eventually_ge_atTop 8] with n hn
      exact ⟨pair_lower p lo hn,middle sz fit n,upper_fixed (by omega) sz fit⟩)
  unfold Both
  norm_num at h ⊢
  exact h

theorem erdos_766_triple_of_check (p : Check 2 2 k m)
    (hk : 6 ≤ k) (lo : m ≤ l) (hi : l ≤ 3*(k-3)) : Both k l (5/3) := by
  have sz : 2+1+(k-4+1) = k := by omega
  have fit : l ≤ (2+1)*(k-4+1) := by omega
  have h := sandwich (a := fun n => forcingNumber n k l) (b := fun n => fixed n k l)
    (C := 2476099) (D := max 8 (k-4)) (u := 5) (v := 3) (by decide)
    (by
      filter_upwards [eventually_ge_atTop (16*100^3)] with n hn
      exact ⟨triple_lower p lo hn,middle sz fit n,upper_fixed (by omega) sz fit⟩)
  unfold Both
  norm_num at h ⊢
  exact h

#print axioms erdos_766_pair_of_check
#print axioms erdos_766_triple_of_check
end Bounds766.Count
