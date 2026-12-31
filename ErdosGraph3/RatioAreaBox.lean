import ErdosGraph3.RatioAreaBase

/-!
# Spreading one exception through a rectangle

Increasing both parameters by at most d costs 21d in radius
and at most 84d in the comparison profile.
-/

noncomputable section
namespace Bounds627.Area
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ} {H : ℕ → ℝ}

lemma product_box (h : s*t ≤ k^2) (u : s ≤ 21*k) (v : t ≤ 21*k)
    (l : i ≤ s+d) (r : j ≤ t+d) :
    i*j ≤ (k+21*d)^2 := by
  refine (Nat.mul_le_mul l r).trans ?_
  nlinarith only [h,Nat.mul_le_mul_right d u,Nat.mul_le_mul_right d v,Nat.zero_le (d^2)]

lemma loss (f : Regular H) (u : 0 < k) (b : ε ≤ 1) (q : (d:ℝ) ≤ ε*k/200) :
    H (k+21*d) + ε/2*((k+21*d:ℕ):ℝ) ≤ H k + ε*k := by
  have g := f k (k+21*d) u (by omega)
  push_cast at g ⊢
  linarith only [g,q,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) d),
    Nat.cast_nonneg (α := ℝ) d]

theorem spread (f : Regular H) (u : 0 < k) (b : ε ≤ 1)
    (q : (d:ℝ) ≤ ε*k/200) (h : s*t ≤ k^2) (a : s ≤ 21*k) (c : t ≤ 21*k)
    (g : H k + ε*k < log (R (s+1) (t+1)))
    (l : i ∈ Icc s (s+d)) (r : j ∈ Icc t (t+d)) :
    Violates H (ε/2) i j := by
  obtain ⟨v,w⟩ := mem_Icc.mp l
  obtain ⟨x,y⟩ := mem_Icc.mp r
  exact ⟨k+21*d,product_box h a c w y,lt_of_le_of_lt (loss f u b q)
    (g.trans_le (log_le_log (Nat.cast_pos.mpr (positive s t))
      (Nat.cast_le.mpr (monotone_pair v x))))⟩
#print axioms product_box
#print axioms loss
#print axioms spread
end Bounds627.Area
