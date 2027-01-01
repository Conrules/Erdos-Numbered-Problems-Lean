import ErdosGraph3.LocalMooreFourteen

/-!
# Transferring one local condition to another

A cap on induced edge counts gives a reverse comparison of H
and then of c. Apply the cap on 4 through 14 vertices.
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

open Filter
variable {q' p' r' : ℕ}

theorem transfer (e : r+q = p.choose 2) (b : r'+q' = p'.choose 2)
    (w : ∀ {V : Type} {G : SimpleGraph V}, Limit G p r → Limit G p' r') (n : ℕ) :
    H p' q' n ≤ H p q n := by
  obtain ⟨G,i,j⟩ := extremal e n
  exact H_upper ((local_iff b).mpr (w i)) j

theorem compare (v : ∀ n, H p' q' n ≤ H p q n) : c p' q' ≤ c p q := by
  refine liminf_le_liminf ?_ (zero_bound p' q') (one_bound p q)
  filter_upwards [eventually_ge_atTop 1] with n l
  have t : 0 < (H p' q' n:ℝ) := by exact_mod_cast H_pos l
  exact div_le_div_of_nonneg_right (log_le_log t (by exact_mod_cast v n))
    (log_nonneg (by exact_mod_cast l))

lemma count (w : 2 ≤ p) :
    (2*(p+2)-5) + (p.choose 2 + 2) = (p+2).choose 2 := by
  rw [pair_count]
  omega

theorem H_upper_four (w : 2 ≤ p) (u : p ≤ 12) (n : ℕ) :
    H (p+2) (p.choose 2+2) n ≤ H 4 3 n :=
  transfer (by decide : 3+3 = (4:ℕ).choose 2) (count w)
    (fun h => range_cap (n := p+2) h (by omega) (by omega)) n

theorem upper_four (w : 2 ≤ p) (u : p ≤ 12) :
    c (p+2) (p.choose 2+2) ≤ c 4 3 :=
  compare (H_upper_four w u)
#print axioms transfer
#print axioms compare
#print axioms H_upper_four
#print axioms upper_four
end Bounds667.Moore
