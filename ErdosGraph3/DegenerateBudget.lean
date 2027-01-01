import ErdosGraph3.DegenerateCost
import ErdosGraph3.RootedBound
import ErdosGraph3.GapDensityEndpoint

/-!
# Paying the off-diagonal cost after placing a forest

Spencer's estimate covers both the cost of the sparse
piece and the full polynomial reserve of the forest
argument. The two pieces do not compete for vertices.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


theorem paid (w : 128 ≤ n) (u : t+1 ≤ 2^h) (l : 2*cost s h d ≤ n) :
    price t d s + reserve n (n+n) ≤ RamseyGaps.diag n := by
  apply Nat.cast_le (α := ℝ) |>.mp
  have a : (price t d s:ℝ) ≤ 2^((n:ℝ)/2) := by
    refine (Nat.cast_le.mpr (cost_bound u s d)).trans ?_
    rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast l
  have b := (Nat.cast_le (α := ℝ)).mpr (polynomial (by omega : 4 ≤ n))
  push_cast at b ⊢
  have v : (2:ℝ) ≤ (n:ℝ)/10 := by
    have c : (128:ℝ) ≤ n := by exact_mod_cast w
    linarith
  linarith only [a,b,exponential w,Density.linear_factor (by omega : 18 ≤ n),
    mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (2:ℝ)^((n:ℝ)/2))]

theorem pay (w : 128 ≤ n) (u : t+1 ≤ 2^h) (l : 2*cost s h d ≤ n) :
    price t d s + 2*n ≤ RamseyGaps.diag n := by
  have z := paid w u l
  unfold reserve at z
  omega

#print axioms paid
#print axioms pay
end Bounds545.Sparse
