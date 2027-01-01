import ErdosGraph3.PairStarMoment

/-!
# A signed estimate for the two bad tails

If both incoming means are at least 1-a, the centered Gram
entry is at most 2a+b except above 1+b. Below 1-(4a+3b) its
odd power is at most -(2a+3b)^p. We retain the exact ratio
of these two thresholds so a balanced tree can use quadratic
tolerance.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

def z (μ : Law V) (F : X → V → ℝ) (x : X) := mean μ (F x)

def join (F : X → V → ℝ) (G : Y → V → ℝ) (s : X × Y) (w : V) :=
  F s.1 w * G s.2 w

def floorMask (μ : Law V) (F : X → V → ℝ) (a : ℝ) (x : X) :=
  ind (1-a ≤ z μ F x)

def high (μ : Law V) (F : X → V → ℝ) (b : ℝ) (x : X) :=
  1+b < z μ F x

def dip (μ : Law V) (F : X → V → ℝ) (G : Y → V → ℝ) (a b : ℝ) (s : X × Y) :=
  1-a ≤ z μ F s.1 ∧ 1-a ≤ z μ G s.2 ∧ z μ (join F G) s < 1-(4*a+3*b)

omit [Fintype X] [Fintype Y] in
lemma center (μ : Law V) (F : X → V → ℝ) (G : Y → V → ℝ) (x : X) (y : Y) :
    gram μ F G x y = z μ (join F G) (x,y) - z μ F x - z μ G y + 1 := by
  calc
    _ = mean μ (fun w => F x w * G y w - F x w - G y w + 1) :=
      mean_eq μ fun _ => by ring
    _ = _ := by rw [mean_add,mean_sub,mean_sub,mean_const]; rfl

lemma exact_tail (x y u : ℝ) (l : 0 ≤ x) (r : 0 ≤ y) (h : u ≤ M)
    (t : 0 ≤ M) (j : 0 ≤ a) (k : 0 ≤ b) (e : Odd p) :
    ind (1-a ≤ x) * ind (1-a ≤ y) * (u-x-y+1)^p +
        (2*a+3*b)^p * ind (1-a ≤ x ∧ 1-a ≤ y ∧ u < 1-(4*a+3*b)) ≤
      (2*a+b)^p + (M+1)^p * ind (1+b < u) := by
  have w := mul_nonneg (show 0 ≤ (M+1)^p by positivity) (ind_pos (1+b < u))
  have f : 0 ≤ (2*a+b)^p := by positivity
  have o := add_nonneg f w
  by_cases s : 1-a ≤ x
  · by_cases v : 1-a ≤ y
    · by_cases i : u < 1-(4*a+3*b)
      · have g := e.pow_le_pow.mpr (show u-x-y+1 ≤ -(2*a+3*b) by linarith only [i,s,v])
        rw [e.neg_pow] at g
        have b₁ : ind (1-a ≤ x ∧ 1-a ≤ y ∧ u < 1-(4*a+3*b)) = 1 :=
          if_pos ⟨s,v,i⟩
        rw [b₁,show ind (1-a ≤ x) = 1 from if_pos s,show ind (1-a ≤ y) = 1 from if_pos v]
        linarith only [g,o]
      have b₁ : ind (1-a ≤ x ∧ 1-a ≤ y ∧ u < 1-(4*a+3*b)) = 0 :=
        if_neg fun h => i h.2.2
      rw [b₁,show ind (1-a ≤ x) = 1 from if_pos s,show ind (1-a ≤ y) = 1 from if_pos v,
        one_mul,one_mul,mul_zero,add_zero]
      by_cases z : 1+b < u
      · rw [show ind (1+b < u) = 1 from if_pos z,mul_one]
        exact le_add_of_nonneg_of_le f (e.pow_le_pow.mpr (by linarith only [l,r,h]))
      exact le_add_of_le_of_nonneg (e.pow_le_pow.mpr (by linarith only [s,v,z])) w
    simpa [ind,v] using o
  simpa [ind,s] using o

#print axioms center
#print axioms exact_tail
end Bounds562.Star
