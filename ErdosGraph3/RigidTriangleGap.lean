import ErdosGraph3.CliqueEarBound
import ErdosGraph3.GapBlockPowers

/-!
# Two removals in the same colour

The two-step off-diagonal gap pays for two closed
neighbourhoods whose union has size below R(n,3).
This budget dominates every fixed linear function of n.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y Z F D' Q' : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ q s : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


def Wide (n : ℕ) := 128 ≤ n ∧ 4*n ≤ R n 3

theorem eventually_wide : ∀ᶠ n : ℕ in atTop, Wide n := by
  have s : (1:ℝ) < Blocks.power 2 := by unfold Blocks.power;norm_num
  filter_upwards [eventually_ge_atTop 128,Blocks.power_grows 2 s
    (by norm_num : (1:ℝ) ≤ 4),Blocks.base_grows 2 (by norm_num : (0:ℝ) < 1)
      (by norm_num : (0:ℝ) < 2)] with n p i j
  rw [Real.rpow_zero,mul_one] at j
  rw [Real.rpow_one] at i
  have b : 4*(n:ℝ) < R 3 n := lt_of_le_of_lt i
    (Blocks.estimate (by omega) (by decide : 2 ≤ 2) j)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Blocks.swap 2 k] at b
  exact ⟨p,by exact_mod_cast b.le⟩

lemma allowance (p : 128 ≤ n) :
    R n (n-2) + R n 3 ≤ RamseyGaps.diag n + 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ n)
  have h := Blocks.join (k+2) k 2
  rw [show 3+k = k+2+1 by omega,show k+2+1-2 = k+1 by omega]
  exact h

lemma reserve_extra (p : 128 ≤ n) : reserve n (n+n) + R n 3 ≤ RamseyGaps.diag n := by
  have q : R n 3 ≤ (n+1)^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Blocks.swap k 2]
    exact (R_choose 2 k).trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) 2))
  have s := Nat.pow_le_pow_left (by omega : 2*n+8 ≤ 4*n) 7
  have b : n+n+(2*n+1)*n + (n+n)*(2*n) + (n+1)^2 ≤ (4*n)^7 := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < 4*n) (by decide : 2 ≤ 7))
    nlinarith
  have y : reserve n (n+n) + R n 3 ≤ 2*(4*n)^7 := by
    unfold reserve
    omega
  have t : (2:ℝ)*(4*(n:ℝ))^7 ≤ RamseyGaps.diag n :=
    (exponential p).trans (Spencer.over (by omega)).le
  exact y.trans (by exact_mod_cast t)

#print axioms eventually_wide
#print axioms allowance
#print axioms reserve_extra
end Bounds545.Rigid
