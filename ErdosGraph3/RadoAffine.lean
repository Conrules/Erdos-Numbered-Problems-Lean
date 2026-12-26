import ErdosGraph3.RadoLoss
import ErdosGraph3.RadoDigraph
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# An explicit bound with leading coefficient (sqrt 17 - 1) / 4

Keep the total deficit H in the induction. Write w = sqrt 17 - 1.
If u vertices survive at independence bound k, then

    H + (wk+6)u <= (wk+6) F(k).

After one minimum-degree deletion, the previous coefficient on the
right is w(k-1)+6. The two units contributed by the cut raise it
to w(k-1)+8. The remaining increase to wk+6 is free since H >= 0.
Completing a square chooses the optimal w for this linear estimate.

These are finite bounds on k(n,3). The asymptotic order n^2 / log n
is known from arXiv:1707.09556.
-/

noncomputable section
namespace Bounds112
open Finset
namespace Affine

def w : ℝ := Real.sqrt 17 - 1

theorem root : w^2 + 2*w = 16 := by
  unfold w
  linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)]

theorem w_lower : 3 ≤ w := by
  unfold w
  nlinarith [Real.sqrt_nonneg 17,Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)]

theorem w_upper : 10000000 * w ≤ 31231057 := by
  nlinarith [root,w_lower]

def F (k : ℝ) : ℝ := (2*w*k^2 + 7*w*k + 113 - 36*w) / 8

theorem positive {k : ℝ} (hk : 0 ≤ k) : 0 ≤ F k := by
  unfold F
  have hw : 0 ≤ w := by linarith [w_lower]
  have hk' := mul_nonneg hw hk
  have := mul_nonneg hw (sq_nonneg k)
  linarith [w_upper]

theorem recurrence (k b : ℝ) :
    (w*k+6) * (F k + 2*(k+1)+1-b) + (4*(k+1)+1)*b + 8*(k+1)+2 - b^2 =
    (w*k+8) * F (k+1) - (b - ((4-w)*k-1)/2)^2 := by
  have r : (w^2 + 2*w - 16) * (2*k^2+9*k) / 8 = 0 := by rw [root]; ring
  unfold F
  linarith only [r]

theorem step {k u v b H J : ℝ} (hk : 0 ≤ k) (hh : 0 ≤ H)
    (size : v + 2*(k+1) + 1 = u + b)
    (loss : H + 2*u + b^2 ≤ J + (4*(k+1)+1)*b + 8*(k+1)+2)
    (ih : J + (w*k+6)*v ≤ (w*k+6)*F k) :
    H + (w*(k+1)+6)*u ≤ (w*(k+1)+6)*F (k+1) := by
  have t := congrArg (fun i => (w*k+6)*i) size
  have a : H + (w*k+8)*u ≤ (w*k+8)*F (k+1) := by
    linarith only [t,loss,ih,recurrence k b,sq_nonneg (b - ((4-w)*k-1)/2)]
  have hw : 0 < w*k+8 := by nlinarith [w_lower]
  have e : u ≤ F (k+1) := le_of_mul_le_mul_left (by linarith only [a,hh]) hw
  linarith only [a,mul_le_mul_of_nonneg_left e (show 0 ≤ w-2 by linarith [w_lower])]

end Affine
open Affine

theorem Limited.affine {V : Type} {G : V → V → Prop} {s : Finset V} {k : ℕ}
    (h : Limited G k s) :
    (deficit G k s : ℝ) + (w*k+6)*(#s : ℝ) ≤ (w*k+6)*F k := by
  induction k generalizing s with
  | zero =>
    have z : #s = 0 := by have := h.order; omega
    simp only [deficit,z,Nat.cast_zero,mul_zero,zero_tsub,zero_add,add_zero]
    exact mul_nonneg (by norm_num) (positive le_rfl)
  | succ k ih =>
    by_cases z : #s = 0
    · have hw : 0 ≤ w := by linarith [w_lower]
      simp only [deficit,z,Nat.cast_zero,mul_zero,zero_tsub,add_zero]
      exact mul_nonneg (by positivity) (positive (by positivity))
    obtain ⟨b,t,cap,_,q⟩ := h.transition (by omega) h.initial
    rw [Nat.cast_succ]
    refine step (by positivity) (by positivity) (b := (b : ℝ)) ?_ ?_ (ih cap)
    · exact_mod_cast q.size
    · exact_mod_cast q.loss

theorem Limited.affine_order {V : Type} {G : V → V → Prop} {s : Finset V} {k : ℕ}
    (h : Limited G k s) : (#s : ℝ) ≤ F k := by
  have hw : 0 ≤ w := by linarith [w_lower]
  have t : 0 < w*k+6 := by positivity
  exact le_of_mul_le_mul_left (le_trans (le_add_of_nonneg_left (by positivity)) h.affine) t

theorem upper_sqrt {n : ℕ} (hn : 1 ≤ n) :
    8 * (dirRamsey3 n : ℝ) ≤ 121 + (Real.sqrt 17 - 1) * (2*(n : ℝ)^2 + 3*n - 41) := by
  obtain _|k := n
  · omega
  have b : Ceiling k ⌊F k⌋₊ :=
    fun _ _ h => Nat.le_floor (Limited.affine_order h)
  have r := (Nat.cast_le (α := ℝ)).mpr b.ramsey
  rw [Nat.cast_add,Nat.cast_one] at r
  rw [Nat.cast_succ]
  change _ ≤ 121 + w * _
  have q := Nat.floor_le (positive (show (0 : ℝ) ≤ k by positivity))
  unfold F at q r
  linarith only [r,q]

theorem erdos112_sqrt {n : ℕ} (hn : 1 ≤ n) :
    8 * (directed n 3 : ℝ) ≤ 121 + (Real.sqrt 17 - 1) * (2*(n : ℝ)^2 + 3*n - 41) := by
  rw [directed_three]
  exact upper_sqrt hn

#print axioms Limited.affine
#print axioms upper_sqrt
#print axioms erdos112_sqrt
end Bounds112
