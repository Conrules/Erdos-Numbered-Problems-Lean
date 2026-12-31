import ErdosGraph3.BicliqueMatrixContribution
import ErdosGraph3.BipartiteCountStars

/-!
# Balancing the colours

Pair the contributions of complementary columns. Convexity
of the binomial coefficient and monotonicity give the bound.
-/

noncomputable section
namespace Bounds560.Matrix
open Finset Real Bounds560.Rows
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y T : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {t u r z : ℝ} {a b m n k : ℕ}

lemma balanced (a : ℕ) (h : m+n = 2*k) :
    2*k.choose a ≤ m.choose a + n.choose a := by
  rcases a with _|a
  · simp
  have f := Bounds766.Count.tangent a m k
  have g := Bounds766.Count.tangent a n k
  have e : m*k.choose a + n*k.choose a = 2*(k*k.choose a) := by
    rw [←add_mul,h,mul_assoc]
  omega

lemma positive (a : ℕ) (d : m+n = 2*k) :
    0 ≤ ((m:ℝ)-k) * ((m.choose a:ℝ)-n.choose a) := by
  rcases le_total m n with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Nat.cast_le.mpr (by omega)))
      (sub_nonpos.mpr (Nat.cast_le.mpr (Nat.choose_le_choose a h)))
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))
    (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.choose_le_choose a h)))

theorem together (d : m+n = 2*k) (p : 0 ≤ (k:ℝ)-a-z) :
    2 * term a z k ≤ term a z m + term a z n := by
  have e : (m:ℝ)+n = 2*k := by exact_mod_cast d
  have l : 2 * (k.choose a:ℝ) ≤ (m.choose a:ℝ) + n.choose a := by
    exact_mod_cast balanced a d
  unfold term
  linarith only [positive a d,mul_le_mul_of_nonneg_right l p,congrArg (· * (n.choose a:ℝ)) e]
#print axioms balanced
#print axioms together
end Bounds560.Matrix
