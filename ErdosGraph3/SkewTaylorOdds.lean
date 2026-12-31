import ErdosGraph3.SkewProfileLower

/-!
# Entropy in the imbalance coordinate

Write p = (1−x)/2. The derivative of log 2 − H(p) with
respect to x is one half of the logarithm of the odds ratio.
-/

noncomputable section
namespace Bounds563.Taylor
open Finset Filter Real Bounds563 Bounds563.Entropy
open scoped Classical

variable {n m r t k j : ℕ} {α β c d p q u v x y z a b : ℝ}

def tol (x : ℝ) := (1-x)/2

def odds (x : ℝ) := (log (1+x) - log (1-x))/2

lemma tol_pos (b : x < 1) : 0 < tol x := by unfold tol;linarith

lemma tol_le (a : 0 ≤ x) : tol x ≤ 1/2 := by unfold tol;linarith

lemma square (a : 0 ≤ x) (b : x < 1) : 0 < 1-x^2 := by nlinarith

lemma deriv_rate (a : 0 ≤ x) (b : x < 1) :
    HasDerivAt (fun u => rate (tol u)) (odds x) x := by
  have v := tol_pos b
  have w := tol_le a
  have l := hasDerivAt_binEntropy v.ne' (by linarith)
  have h : HasDerivAt tol (-1/2) x := ((hasDerivAt_id' x).const_sub 1).div_const 2
  have j := (l.comp x h).const_sub (log 2)
  have e : -((log (1-tol x) - log (tol x)) * (-1/2)) = odds x := by
    rw [show 1-tol x = (1+x)/2 by unfold tol;ring,tol,odds,
      log_div (by linarith) (by norm_num),log_div (by linarith) (by norm_num)]
    ring
  rw [←e]
  exact j

lemma deriv_odds (a : 0 ≤ x) (b : x < 1) :
    HasDerivAt odds (1/(1-x^2)) x := by
  have h := ((hasDerivAt_id' x).const_add 1).log (by linarith)
  have g := ((hasDerivAt_id' x).const_sub 1).log (by linarith)
  have v := ((h.sub g).div_const 2)
  have c : 0 < 1+x := by linarith
  have e : 0 < 1-x := by linarith
  have l := square a b
  convert! v using 1
  field_simp
  ring
#print axioms deriv_rate
#print axioms deriv_odds
end Bounds563.Taylor
