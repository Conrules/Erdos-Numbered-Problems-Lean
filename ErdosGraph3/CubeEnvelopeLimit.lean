import ErdosGraph3.CubeEnvelopeCubic

/-!
# A one-color upper bound through the entire interval

For 0 ≤ x ≤ 1/2 the infimum F at edge density 1/2+x is
at most 2x² + ((68+28√7)/27)x³. The quotient F(1/2+x)/x²
has a right-hand limit between zero and two, inclusive.
No positive lower bound for the limit is proved.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Shape Filter Topology

theorem erdos_86_cubic_upper {x : ℝ} (h : 0 ≤ x) (l : x ≤ 1/2) :
    profile (1/2+x) ≤ 2*x^2 + ((68+28*Real.sqrt 7)/27)*x^3 :=
  Envelope.cubic h l

theorem erdos_86_cubic_examples {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (h : 0 ≤ x) (l : x ≤ 1/2) :
    ∃ H : Graph n, H ≤ cube n ∧ (1/2+x)*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ∧
      (squareCount H : ℝ) ≤
        (2*x^2 + ((68+28*Real.sqrt 7)/27)*x^3 + 6/((n:ℝ)-1))*squareCount (cube n) := by
  obtain ⟨H,b,w,z⟩ := Rate.upper hn (by positivity : 0 ≤ 1/2+x) (by linarith only [l])
  exact ⟨H,b,w,z.trans (mul_le_mul_of_nonneg_right
    (add_le_add (erdos_86_cubic_upper h l) le_rfl) (Nat.cast_nonneg _))⟩

theorem erdos_86_quadratic_coefficient :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 2 ∧
      Tendsto (fun p => profile p / (p-1/2)^2) (𝓝[>] (1/2:ℝ)) (𝓝 c) ∧
      (∀ p : ℝ, 1/2 ≤ p → p ≤ 1 → c*(p-1/2)^2 ≤ profile p) ∧
      ∀ n : ℕ, 0 < n → c*(Critical.extreme n-1/2)^2*n ≤ Critical.extreme n :=
  ⟨Scale.coefficient,Scale.coeff_nn,Envelope.twice,Scale.quadratic_limit,
    fun _ h l => Scale.floor h l,fun _ hn => Scale.finite_cap hn⟩

#print axioms erdos_86_cubic_upper
#print axioms erdos_86_cubic_examples
#print axioms erdos_86_quadratic_coefficient
end Bounds86
