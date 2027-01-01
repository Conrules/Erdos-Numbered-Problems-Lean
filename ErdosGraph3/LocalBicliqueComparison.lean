import ErdosGraph3.LocalBicliqueInfimum

/-!
# Erdős 667 from q = 4 to 5 at p = 5

The strict increase at this step is equivalent to a power
saving over quadratic growth for K₂,₃ versus a clique.
Other steps at p = 5 remain outside this equivalence.
-/

noncomputable section
namespace Bounds667.Pair
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Square (NoTri)
open scoped Classical

open Filter
open Bounds627.Scale (logs loglog)
open scoped Topology
variable {R : ℕ → ℕ} {k n m p q : ℕ} {a u v ε C : ℝ}

theorem relation : Relation (R2 3) 5 5 := by
  refine ⟨lower (p := 3) (r := 5) (by decide) (by decide),
    49 * Square.penalty,mul_pos (by norm_num) Square.penalty_pos,?_⟩
  intro n k i j t v
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨b,a,l,u⟩ := Square.bits i j
  have w := upper (b := b+1) v (by omega)
    (l.trans_lt (by
      rw [pow_succ]
      have : 0 < 2^b := by positivity
      omega))
  have k : H 5 5 n ≤ 49*(2*b+1)*m.succ :=
    w.trans (Nat.mul_le_mul (by omega) (Nat.le_succ _))
  rw [mul_assoc 49]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u
    (by norm_num : (0:ℝ) ≤ 49)) (Nat.cast_nonneg _))
  exact_mod_cast k

theorem place : c 5 4 = 1/2 ∧ 1/2 ≤ c 5 5 ∧ c 5 5 ≤ 3/5 := by
  refine ⟨exact_mid (p := 3) (by decide),square_root (p := 3) (r := 5)
    (by decide) (by decide),?_⟩
  refine (Bounds667.upper (p := 5) (r := 5) (by decide) (by decide) (by decide)).trans ?_
  norm_num

theorem five_jump : c 5 4 < c 5 5 ↔ Saving (R2 3) := by
  rw [place.1]
  exact relation.saving

theorem five_exponent :
    sInf {u : ℝ | 0 < u ∧ Rate (R2 3) u} = 1 / c 5 5 :=
  relation.exponent (lt_of_lt_of_le (by norm_num) place.2.1)

theorem necessary (h : Strict 5) : Saving (R2 3) :=
  five_jump.mp (h (show 4 ∈ Set.Icc (1:ℕ) 7 from ⟨by decide,by decide⟩)
    (show 5 ∈ Set.Icc (1:ℕ) 7 from ⟨by decide,by decide⟩) (by decide))
#print axioms relation
#print axioms place
#print axioms five_jump
#print axioms five_exponent
#print axioms necessary
end Bounds667.Pair
