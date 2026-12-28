import ErdosGraph3.CubeDenseRound

/-!
# The unrestricted high-density square curve

Uniformly for edge density thresholds p between 3/4 and 1, the
minimum fraction of complete coordinate squares is 3p² - 2p up
to an absolute error of 1/(n-1) for n ≥ 3. The construction is
given in CubeDenseLift. In particular, this value at p = 3/4 is
3/16, smaller than the ordered-rule value of 1/4.

This is a partial result in the setting of Erdős problem 86.
The open question is at much lower density.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Filter

theorem erdos_86_dense_band {n : ℕ} (hn : 3 ≤ n) (p η : ℝ)
    (hp : 3/4 ≤ p) (fp : p ≤ 1) (l : 1 ≤ η*((n:ℝ)-1)) :
    (∀ H : Graph n, H ≤ cube n → p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
      (3*p^2-2*p-η)*squareCount (cube n) ≤ (squareCount H : ℝ)) ∧
    (∃ H : Graph n, H ≤ cube n ∧ p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ∧
      (squareCount H : ℝ) ≤ (3*p^2-2*p+η)*squareCount (cube n)) :=
  ⟨fun _ h e => Dense.lower_band (by omega) h (by linarith only [hp]) e l,
    Dense.upper_band hn hp fp l⟩

theorem erdos_86_dense_limit (η : ℝ) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 3/4 ≤ p → p ≤ 1 →
      (∀ H : Graph n, H ≤ cube n → p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (3*p^2-2*p-η)*squareCount (cube n) ≤ (squareCount H : ℝ)) ∧
      (∃ H : Graph n, H ≤ cube n ∧ p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ∧
        (squareCount H : ℝ) ≤ (3*p^2-2*p+η)*squareCount (cube n)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/η)
  filter_upwards [eventually_ge_atTop (m+3)] with n hn p hp fp
  apply erdos_86_dense_band (by omega) p η hp fp
  have t : (m:ℝ) ≤ (n:ℝ)-1 :=
    le_sub_iff_add_le.mpr (by exact_mod_cast (show m+1 ≤ n by omega))
  linarith only [(div_lt_iff₀ he).mp hm,mul_le_mul_of_nonneg_left t he.le]

#print axioms erdos_86_dense_band
#print axioms erdos_86_dense_limit
end Bounds86
