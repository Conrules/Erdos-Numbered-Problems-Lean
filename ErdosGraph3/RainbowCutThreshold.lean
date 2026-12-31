import ErdosGraph3.RainbowCutShrink

/-!
# An explicit scale for any number of contractions

All parameters are finite. The threshold is deliberately
large because a single step may double the error for
each of many removed squares.
-/

noncomputable section
namespace Bounds810.Cuts
open Finset SimpleGraph Filter
open scoped Classical

variable {X Y : Type*} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A S D : Finset X} {B T C : Finset Y} {i : Fin n}
  {θ r μ ρ ε δ : ℝ}

def width (r δ : ℝ) : ℕ := ⌈(r*δ)⁻¹⌉₊

lemma width_spec (pr : 0 < r) (pd : 0 < δ) : 1 ≤ (width r δ:ℝ)*r*δ := by
  rw [mul_assoc]
  have p : 0 < r*δ := by positivity
  exact (inv_mul_cancel₀ p.ne').symm.le.trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) p.le)

def threshold (θ r : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, δ =>
    max (2/(θ*r*δ)) (threshold θ r k (δ/2^(width r δ)))

theorem iterate (pt : 0 < θ) (pr : 0 < r) (L : Latin R c)
    (k : ℕ) (pd : 0 < δ) (s : threshold θ r k δ ≤ n) :
    Uniform R θ (2*r+(ratio θ r)^k) n (δ*n^2) := by
  induction k generalizing δ with
  | zero =>
    intro A B b
    rw [pow_zero]
    have d := mul_le_mul_of_nonneg_left (show (#B:ℝ) ≤ n by exact_mod_cast b)
      (Nat.cast_nonneg (α := ℝ) #A)
    linarith only [excess_le R pt.le A B,d,show 0 ≤ r*n*#A by positivity,
      show 0 ≤ δ*(n:ℝ)^2 by positivity]
  | succ k ih =>
    rw [threshold,max_le_iff] at s
    have b := (div_le_iff₀ (show 0 < θ*r*δ by positivity)).mp s.1
    rw [pow_succ']
    apply Uniform.shrink pt pr pd _ (width_spec pr pd) (by linarith only [b])
      (pow_nonneg (ratio_pos pt pr).le _) L
    exact ih (by positivity) s.2

#print axioms width_spec
#print axioms iterate
end Bounds810.Cuts
