import ErdosGraph3.CubeSweepApprox

/-!
# Uniform sharp asymptotics at every density above one half

For each tolerance η there is one dimension threshold that
works for all excesses ε in [0,1/2]. Among ordered subgraphs
with density at least 1/2 + ε, the least possible fraction of
coordinate squares differs from 4ε² by at most η. The theorem
includes both the lower bound and existence of a matching graph.

The order hypothesis is essential to the argument here. No
unconditional solution of https://www.erdosproblems.com/86
is asserted.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Filter

theorem erdos_86_ordered_limit (η : ℝ) (hp : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/2 →
      (∀ H : Graph n, H ≤ cube n → OrderedRule H →
        (1/2+ε)*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (4*ε^2-η)*squareCount (cube n) ≤ (squareCount H : ℝ)) ∧
      (∃ H : Graph n, H ≤ cube n ∧ OrderedRule H ∧
        (1/2+ε)*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ∧
        (squareCount H : ℝ) ≤ (4*ε^2+η)*squareCount (cube n)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (44 / η)
  have z : 44 ≤ η * m := by linarith only [(div_lt_iff₀ hp).mp hm]
  filter_upwards [eventually_ge_atTop (m^2+m+2)] with n hn ε he fe
  have p : 2 ≤ n := by omega
  have w : (1 : ℝ) ≤ Real.sqrt n := by
    exact Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ n by omega))
  have a : (m : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show m^2 ≤ n by omega))
  have e := mul_le_mul_of_nonneg_left a hp.le
  have v := mul_le_mul_of_nonneg_right (z.trans e) (Real.sqrt_nonneg n)
  rw [mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _)] at v
  have t : 40*Real.sqrt n + 4 ≤ η*n := by linarith only [w,v]
  have r : (m : ℝ) ≤ (n:ℝ)-1 :=
    le_sub_iff_add_le.mpr (by exact_mod_cast (show m+1 ≤ n by omega))
  have u : 2 ≤ η*((n:ℝ)-1) := by
    linarith only [z,mul_le_mul_of_nonneg_left r hp.le]
  exact ⟨fun _ h s => Sweep.lower_band (by omega) he fe hp.le t h s,Sweep.upper_band p he fe u⟩

#print axioms erdos_86_ordered_limit
end Bounds86
