import ErdosGraph3.BicliqueMatrixParameters

/-!
# The diagonal rectangle bound

For n = r⁴ and r ≥ 8, force a monochromatic square in a matrix
of width just over e·2ⁿ(n − r²/2 + 8r + 5) and height at most n²/2.
-/

noncomputable section
namespace Bounds560.Matrix
open Finset Real Bounds560.Rows
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y T : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {t u r z : ℝ} {a b m n k : ℕ}

lemma absorb (a : 8 ≤ r) (h : r^4 = (b:ℝ)+2) (p : (r^4)^2/2-3*r^4 ≤ denom k b) :
    budget k b r ≤ denom k b * intercept r := by
  have pr : 0 < r := by linarith
  have u := mul_le_mul_of_nonneg_left (scale a).2 (show 0 ≤ 2*r^4 by positivity)
  have j := mul_le_mul_of_nonneg_right p (show 0 ≤ 6*r+5 by positivity)
  have w : 512 ≤ r^3 := by linarith only [pow_le_pow_left₀ (by norm_num) a 3]
  have g : 2*r^4 * level r + 3*r^9 ≤ denom k b * (6*r+5) := by
    linarith only [u,j,mul_le_mul_of_nonneg_right w (pow_nonneg pr.le 5),
      mul_le_mul_of_nonneg_right a (pow_nonneg pr.le 4),pow_nonneg pr.le 4]
  have e : intercept r = level r + (6*r+5) := by unfold intercept level;ring
  rw [e]
  unfold budget
  have f : 2*(k:ℝ)-b = denom k b + 2*r^4 := by unfold denom;linarith only [h]
  rw [f]
  linarith only [g]

theorem square (A : V → W → Prop) (a : 4096 ≤ n) (e : #X = 2*halfSide n)
    (j : 8 ≤ r) (q : r^4 = (n:ℝ)) (l : 2^n * exp 1 * intercept r < (#Y:ℝ)) :
    rectangle A X Y n n ∨ rectangle (flip A) X Y n n := by
  let b := n-2
  have m : b+2 = n := Nat.sub_add_cancel (by omega)
  have c : (b:ℝ)+2 = n := by exact_mod_cast m
  obtain ⟨p,w,d,s⟩ := parameters a m
  have v := absorb j (q.trans c.symm) (k := halfSide n) (by rw [q];exact d)
  have f := force (Y := Y) A j e q.ge s p w v (by rw [m];exact l)
  rwa [m] at f
#print axioms absorb
#print axioms square
end Bounds560.Matrix
