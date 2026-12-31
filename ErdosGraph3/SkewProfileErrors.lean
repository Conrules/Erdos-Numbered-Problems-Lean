import ErdosGraph3.SkewProfileBase

/-!
# Rounding the density requirement

At a fixed number of groups the loss from rounding all
tolerances is at most linear in their common size.
-/

noncomputable section
namespace Bounds563.Profile
open Finset SimpleGraph Filter Real Bounds563 Bounds563.Select Bounds563.Plan Bounds563.Entropy
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℝ}

theorem errors (t : ℕ) (a : proper L) :
    Plan.error t (schedule t L) ≤ L.length * (t:ℝ)*(t-1) + bias L * t*(t+1) := by
  induction L with
  | nil => simp [schedule,Plan.error,bias]
  | cons p L ih =>
    obtain ⟨⟨h,_⟩,b⟩ := proper_cons.mp a
    rw [show schedule t (p::L) = mode t p :: schedule t L from rfl,Plan.error,order_eq,
      bias,List.length_cons,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    linarith only [ih b,mul_le_mul_of_nonneg_right (low t h)
      (show 0 ≤ (L.length:ℝ)*t by positivity)]

def slack (α : ℝ) (L : List ℝ) := α * (L.length:ℝ)^2 - L.length - bias L

lemma acceptable (a : proper L)
    (h : α * L.length - L.length + bias L ≤ t * slack α L) :
    Plan.error t (schedule t L) ≤
      α * (order t (schedule t L):ℝ) * (order t (schedule t L)-1) := by
  rw [order_eq,Nat.cast_mul]
  unfold slack at h
  linarith only [errors t a,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg t)]

lemma log_size (i : 0 < t) (a : proper L) :
    log (4*(t:ℝ)^2 * (need t (schedule t L))^2) ≤
      2*cost L*t + (2*L.length + 2)*log (t+1:ℝ) + (log 4 + 2*extra L) := by
  have b := zero_lt_one.trans_le (need_one (fits t a))
  have v : 0 < (t:ℝ) := by exact_mod_cast i
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  push_cast
  linarith only [log_need t a,log_le_log v (show (t:ℝ) ≤ t+1 by linarith)]
#print axioms errors
#print axioms acceptable
#print axioms log_size
end Bounds563.Profile
