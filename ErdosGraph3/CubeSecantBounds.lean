import ErdosGraph3.CubeSecantTail

/-!
# Upper bounds below density three quarters

For the limiting minimum one-color square density at 1/2+x,
the coefficient in the cubic upper correction can be taken
to be 116/25 throughout [0,1/4], or 9/2 with a sixth-order
remainder on [0,1/8]. These are upper bounds only.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Shape Secant

theorem erdos_86_mesh {x s : ℝ} {r : ℕ} (p : 0 < x) (hs : s = 2^r)
    (l : 1/4 < s*x) (u : s*x ≤ 1/2) :
    profile (1/2+x) ≤ (2+3/s)*x^2-x/(2*s^2)+(2+3/s)*x^3/(2*s^3) :=
  full_band p hs l u

theorem erdos_86_sixth {x : ℝ} (p : 0 ≤ x) (b : x ≤ 1/8) :
    profile (1/2+x) ≤ 2*x^2+(9/2)*x^3+40*x^6 :=
  tail p b

theorem erdos_86_secants {x : ℝ} (p : 0 ≤ x) (b : x ≤ 1/4) :
    profile (1/2+x) ≤ 2*x^2+(116/25)*x^3 := by
  rcases le_or_gt x (1/8) with t|t
  · have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p t 3) (pow_nonneg p 3)
    linarith only [tail p t,e,pow_nonneg p 3]
  exact first t b

theorem erdos_86_secant_examples {x : ℝ} (p : 0 ≤ x) (b : x ≤ 1/4)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ H : Graph n, H ≤ cube n ∧ (1/2+x)*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ∧
      (squareCount H : ℝ) ≤
        (2*x^2 + (116/25)*x^3 + 6/((n:ℝ)-1))*squareCount (cube n) := by
  obtain ⟨H,v,w,z⟩ := Rate.upper hn (by positivity : 0 ≤ 1/2+x) (by linarith only [b])
  exact ⟨H,v,w,z.trans (mul_le_mul_of_nonneg_right
    (add_le_add (erdos_86_secants p b) le_rfl) (Nat.cast_nonneg _))⟩

#print axioms erdos_86_mesh
#print axioms erdos_86_sixth
#print axioms erdos_86_secants
#print axioms erdos_86_secant_examples
end Bounds86
