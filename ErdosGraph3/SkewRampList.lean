import ErdosGraph3.SkewTaylorEnvelope

/-!
# Tolerances with linearly changing imbalance

Odd weights describe the influence of each group. Take its
imbalance proportional to its weight, with scale z.
-/

noncomputable section
namespace Bounds563.Ramp
open Finset Filter Real Bounds563 Bounds563.Taylor Bounds563.Profile
open scoped Classical

variable {n m r t k j : ℕ} {α β c d p q u v x y z a b : ℝ}

def second (m : ℝ) := m*(4*m^2-1)/3

def fourth (m : ℝ) := m*(4*m^2-1)*(12*m^2-7)/15

lemma second_step (x : ℝ) : second (x+1) = (2*x+1)^2 + second x := by
  unfold second
  ring

lemma fourth_step (x : ℝ) : fourth (x+1) = (2*x+1)^4 + fourth x := by
  unfold fourth
  ring

def ramp (z : ℝ) : ℕ → List ℝ
  | 0 => []
  | j+1 => tol ((2*(j:ℝ)+1)*z) :: ramp z j

lemma length (z : ℝ) (m : ℕ) : (ramp z m).length = m := by
  induction m with
  | zero => rfl
  | succ j ih => rw [ramp,List.length_cons,ih]

theorem load (z : ℝ) (m : ℕ) :
    weighted (ramp z m) = (m:ℝ)^2/2 - z*second m/2 := by
  induction m with
  | zero => simp [ramp,weighted,second]
  | succ j ih =>
    rw [ramp,weighted,length,ih,Nat.cast_succ,second_step,tol]
    ring
#print axioms second_step
#print axioms fourth_step
#print axioms load
end Bounds563.Ramp
