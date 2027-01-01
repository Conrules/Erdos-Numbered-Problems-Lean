import ErdosGraph3.ColexBinomial

/-!
# An exponentially smaller additive error

For n at least 180 the displayed error 2^(n/3) also
absorbs costs needed in the off-diagonal argument.
No limiting estimates are used in this calculation.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

lemma overhead (l : 180 ≤ n) (s : 64*r ≤ n) (t : 64*f ≤ n) :
    loss n (cost n r f) + loss n (2*cost n r f) + cost n r f + 1 ≤ 2^((n:ℝ)/3) := by
  have h : (180:ℝ) ≤ n := by exact_mod_cast l
  have a : (n:ℝ)/6 + 1 ≤ 2^((n:ℝ)/4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg n),
      Nat.cast_nonneg (α := ℝ) n]
  have v : 32768 * (2:ℝ)^((n:ℝ)/4) ≤ 2^((n:ℝ)/3) := by
    rw [show (32768:ℝ) = 2^(15:ℝ) by norm_num,←Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h])
  unfold loss
  push_cast
  linarith only [v,a,cost_small s t,Nat.cast_nonneg (α := ℝ) n]

theorem Shape.third [Fintype V] (g : Shape G n r f)
    (l : 180 ≤ n) (s : 128*r ≤ n) (t : 64*f ≤ n) :
    (diagonalGraphRamsey G:ℝ) ≤ diag n + 2^((n:ℝ)/3) := by
  have z := g.finite (by omega) (by omega) (by omega)
  have v := overhead l (show 64*r ≤ n by omega) t
  unfold loss at z v
  push_cast at v
  linarith only [z,v,Nat.cast_nonneg (α := ℝ) (cost n r f)]

#print axioms overhead
#print axioms Shape.third
end Bounds545
