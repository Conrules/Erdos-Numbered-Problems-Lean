import ErdosGraph3.ShortJumpScale
import ErdosGraph3.ShortJumpPad
import ErdosGraph3.BipartiteCountTable

/-!
# Stronger explicit lower constants for the star tests

The pair test now gives n³ ≤ 12(f₁−1)² and the triple test
gives n⁵ ≤ 60(f₁−1)³ past their stated cutoffs. The latter
applies to eight vertices and fourteen edges.
-/

noncomputable section
namespace Bounds766.Sampling
open Finset SimpleGraph Bounds766.Growth
open scoped Classical

variable {k l n m p r a b : ℕ}

theorem lower_three (d : Count.Check 2 2 k m) (w : m ≤ l) (h : 3000000 ≤ n) :
    n^5 ≤ 60*(best n k l)^3 := by
  obtain ⟨q,p,u,a,b⟩ := brown_order h
  rcases le_total (2*q^3) n with v|v
  · exact padded_cube u.le a (Nat.le_sub_one_of_lt (Count.triple_embed d w p (by omega) v))
  have f : q^4*(q-1) ≤ best (2*q^3) k l :=
    Nat.le_sub_one_of_lt (Count.triple_embed d w p (by omega) le_rfl)
  have j := (Nat.mul_le_mul_right (n-1) (Nat.mul_le_mul_right n f)).trans
    (thin (by omega) v k l)
  apply sampled_cube (by omega) b
  apply sampled_density u.le (by omega) (q^2) _ (by positivity)
  rwa [show (q^2)^2 = q^4 by ring,show 2*q*q^2 = 2*q^3 by ring]

theorem lower_two (d : Count.Check 1 1 k m) (w : m ≤ l) (h : 30000 ≤ n) :
    n^3 ≤ 12*(best n k l)^2 := by
  obtain ⟨q,p,u,a,b⟩ := polarity_order h
  rcases le_total (2*q^2) n with v|v
  · exact padded_square u.le a (Nat.le_sub_one_of_lt (Count.pair_embed d w p v))
  have f : q^2*(q-1) ≤ best (2*q^2) k l :=
    Nat.le_sub_one_of_lt (Count.pair_embed d w p le_rfl)
  have j := (Nat.mul_le_mul_right (n-1) (Nat.mul_le_mul_right n f)).trans
    (thin (by omega) v k l)
  apply sampled_square (by omega) b
  apply sampled_density u.le (by omega) q _ (by omega)
  rwa [show 2*q*q = 2*q^2 by ring]

theorem lower_fourteen (h : 3000000 ≤ n) :
    n^5 ≤ 60*(best n 8 14)^3 :=
  lower_three (Count.three_check (by decide : 8 ≤ 8) (by decide)) (by decide) h

#print axioms lower_three
#print axioms lower_two
#print axioms lower_fourteen
end Bounds766.Sampling
