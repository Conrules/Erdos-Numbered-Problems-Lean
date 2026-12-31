import ErdosGraph3.RainbowCutPeel

/-!
# Contraction of the excess coefficient

If the set of rows is too small we use the allowed
absolute error. Otherwise a bounded number of negative
squares suffices. The contraction factor is independent
of this number and of the absolute error.
-/

noncomputable section
namespace Bounds810.Cuts
open Finset SimpleGraph Filter
open scoped Classical

variable {X Y : Type*} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A S D : Finset X} {B T C : Finset Y} {i : Fin n}
  {θ r μ ρ ε δ : ℝ}

def ratio (θ r : ℝ) := (1 + θ*r/2)⁻¹

lemma ratio_pos (pt : 0 < θ) (pr : 0 < r) : 0 < ratio θ r := by
  unfold ratio
  positivity

lemma ratio_lt (pt : 0 < θ) (pr : 0 < r) : ratio θ r < 1 :=
  inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (by positivity))

lemma contract_arith {a v : ℝ} (pt : 0 < θ) (pr : 0 < r) (pe : 0 ≤ ε)
    (h : (1+θ*r/2)*v ≤ (2*r+ρ+θ*r/2*(2*r))*a + ε) :
    v ≤ (2*r + ratio θ r * ρ)*a + ε := by
  have q : 0 < 1+θ*r/2 := by positivity
  have e : (1+θ*r/2)*ratio θ r = 1 := mul_inv_cancel₀ q.ne'
  apply le_of_mul_le_mul_left _ q
  linarith only [h,congrArg (fun x => x*ρ*a) e,show 0 ≤ θ*r/2*ε by positivity]

lemma Uniform.shrink (pt : 0 < θ) (pr : 0 < r) (pd : 0 < δ) (k : ℕ)
    (width : 1 ≤ k*r*δ) (big : 2 ≤ θ*r*δ*n) (h : 0 ≤ ρ) (L : Latin R c)
    (U : Uniform R θ (2*r+ρ) n (δ/2^k*n^2)) :
    Uniform R θ (2*r+ratio θ r*ρ) n (δ*n^2) := by
  intro A B hb
  have b : (#B:ℝ) ≤ n := by exact_mod_cast hb
  rcases le_total (#A:ℝ) (δ*n) with a|a
  · have p := ratio_pos pt pr
    have w := mul_le_mul a b (Nat.cast_nonneg _) (by positivity)
    exact (excess_le R pt.le A B).trans (w.trans (by
      rw [mul_assoc δ,← sq]
      exact le_add_of_nonneg_left (by positivity)))
  have x : 2 ≤ θ*r*#A := by
    linarith only [big,mul_le_mul_of_nonneg_left a (show 0 ≤ θ*r by positivity)]
  have y : (#B:ℝ) ≤ k*r*#A := by
    linarith only [b,mul_le_mul_of_nonneg_right width (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left a (show 0 ≤ (k:ℝ)*r by positivity)]
  have e := (peel U pt.le pr.le (by positivity) L x k y).contract hb
  rw [← mul_assoc ((2:ℝ)^k),mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] at e
  rw [mul_assoc (2*r+_)]
  apply contract_arith pt pr (by positivity)
  linarith only [e]

#print axioms ratio_lt
#print axioms contract_arith
#print axioms Uniform.shrink
end Bounds810.Cuts
