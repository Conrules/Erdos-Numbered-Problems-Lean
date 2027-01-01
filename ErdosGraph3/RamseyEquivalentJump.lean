import ErdosGraph3.RamseyEquivalentThree
import ErdosGraph3.ErdosRadoAny

/-!
# Passing a lower bound through the stepping rule

One more logarithm absorbs the constant factor lost in the
first logarithm, with arbitrarily small additive error. Allow
different schedules of target sizes for the two uniformities.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86 Filter Real Topology Asymptotics
open scoped Classical

variable {i j k m n r : ℕ} {x y a b d : ℝ}
  {f g : ℕ → ℕ}

lemma jump_cost (i : 2 ≤ m) (h : 2^(R r m - 1) < R (r+1) n) :
    log (R r m) ≤ log (log (R (r+1) n)) + (-log (log 2/2)) := by
  have l : 0 < log 2 := log_pos (by norm_num)
  have q : 2 ≤ R r m := i.trans (size_le r m)
  have z : 0 < R r m := by omega
  have a : (2:ℝ)^(R r m - 1) ≤ R (r+1) n := by exact_mod_cast h.le
  have v := log_le_log (by positivity) a
  rw [log_pow,Nat.cast_sub (by omega),Nat.cast_one] at v
  have t : (2:ℝ) ≤ R r m := by exact_mod_cast q
  have u : (R r m:ℝ) * (log 2 / 2) ≤ log (R (r+1) n) := by
    linarith only [v,mul_le_mul_of_nonneg_right t l.le]
  have s := log_le_log (by positivity) u
  rw [log_mul (by positivity) (by positivity)] at s
  linarith only [s]

theorem jump (p : 3 ≤ r) (u : Tendsto f atTop atTop) (v : Tendsto g atTop atTop)
    (h : ∀ᶠ k in atTop, 2^(R r (f k) - 1) < R (r+1) (g k)) (e : 0 < a) :
    ∀ᶠ k in atTop, L r (f k) ≤ L (r+1) (g k) + a := by
  have w : ∀ᶠ k in atTop, log (R r (f k)) ≤
      log (log (R (r+1) (g k))) + (-log (log 2/2)) := by
    filter_upwards [h,u.eventually (eventually_ge_atTop 2)] with k s t
    exact jump_cost t s
  have z := smooth_many ((grow r 1).comp u) ((grow (r+1) 2).comp v) w e (r-3)
  filter_upwards [z] with k i
  unfold L
  rw [show r-1 = (r-3+1)+1 by omega,show r+1-1 = (r-3+1)+2 by omega,
    Function.iterate_add_apply,Function.iterate_add_apply]
  exact i

theorem chain (p : 4 ≤ r) (u : Tendsto f atTop atTop) (v : Tendsto g atTop atTop)
    (h : ∀ᶠ k in atTop, 2*f k-1+2*(r-4) ≤ g k) (e : 0 < a) :
    ∀ᶠ k in atTop, L 3 (f k) ≤ L r (g k)+a := by
  induction r,p using Nat.le_induction generalizing g a with
  | base =>
    apply jump (r := 3) le_rfl u v _ e
    filter_upwards [h,u.eventually (eventually_ge_atTop 2)] with k i j
    exact (Step.Spine.triple j).trans_le (target_mono (by omega))
  | succ r p ih =>
    have t : Tendsto (fun k => g k - 2) atTop atTop := by
      refine tendsto_atTop.2 fun m => ?_
      filter_upwards [v.eventually (eventually_ge_atTop (m+2))] with k y
      exact show m ≤ g k - 2 by omega
    have b := ih t (by
      filter_upwards [h] with k i
      exact show 2*f k-1+2*(r-4) ≤ g k-2 by omega) (half_pos e)
    have j := jump (show 3 ≤ r by omega) t v (by
      filter_upwards [v.eventually (eventually_ge_atTop (r+5))] with k y
      exact (Step.Spine.additive p (show r+3 ≤ g k-2 by omega)).trans_le
        (target_mono (by omega))) (half_pos e)
    filter_upwards [b,j] with k x y
    linarith only [x,y]

#print axioms jump
#print axioms chain
end Bounds562.Rado
