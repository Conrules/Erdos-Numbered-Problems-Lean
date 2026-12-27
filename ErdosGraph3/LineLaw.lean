import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Finite averages for the edge-distance problem

All expectations below are finite sums. We use the same rules
for the stationary measure and each conditional transition
measure. The rules do not require the weights to be positive
on every point.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

structure Law (V : Type*) [Fintype V] where
  mass : V → ℝ
  nn : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law
variable (a : Law V) (b : Law W)

def E (f : V → ℝ) := ∑ x, a.mass x * f x

theorem mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) : a.E f ≤ a.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (a.nn x)

theorem congr {f g : V → ℝ} (h : ∀ x, f x = g x) : a.E f = a.E g :=
  congrArg a.E (funext h)

theorem const (r : ℝ) : a.E (fun _ => r) = r := by
  rw [E,← sum_mul,a.total,one_mul]

theorem add (f g : V → ℝ) : a.E (fun x => f x + g x) = a.E f + a.E g := by
  simp only [E,mul_add,sum_add_distrib]

theorem sub (f g : V → ℝ) : a.E (fun x => f x - g x) = a.E f - a.E g := by
  simp only [E,mul_sub,sum_sub_distrib]

theorem left (r : ℝ) (f : V → ℝ) : a.E (fun x => r*f x) = r*a.E f := by
  simp only [E,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem right (r : ℝ) (f : V → ℝ) : a.E (fun x => f x*r) = a.E f*r := by
  simp only [E,mul_assoc,sum_mul]

theorem nnE {f : V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ a.E f :=
  (a.const _).symm.le.trans (a.mono h)

theorem le {f : V → ℝ} {r : ℝ} (h : ∀ x, f x ≤ r) : a.E f ≤ r :=
  (a.mono h).trans_eq (a.const r)

theorem sq (f : V → ℝ) : a.E f ^ 2 ≤ a.E (fun x => f x ^ 2) := by
  have b := a.mono (f := fun x => 2*a.E f*f x - a.E f ^2)
    (g := fun x => f x^2) fun x => by linarith only [sq_nonneg (f x - a.E f)]
  rw [a.sub,a.left,a.const] at b
  linarith only [b]

theorem commute (f : V → W → ℝ) :
    a.E (fun x => b.E (f x)) = b.E (fun y => a.E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def J (f : V → V → ℝ) := a.E fun x => a.E (f x)

theorem jswap (f : V → V → ℝ) : a.J f = a.J (fun x y => f y x) := a.commute a f

theorem jmono {f g : V → V → ℝ} (h : ∀ x y, f x y ≤ g x y) : a.J f ≤ a.J g :=
  a.mono fun x => a.mono (h x)

theorem jcongr {f g : V → V → ℝ} (h : ∀ x y, f x y = g x y) : a.J f = a.J g :=
  congrArg a.J (funext fun x => funext (h x))

theorem jconst (r : ℝ) : a.J (fun _ _ => r) = r := by simp only [J,const]

theorem jadd (f g : V → V → ℝ) :
    a.J (fun x y => f x y + g x y) = a.J f + a.J g := by simp only [J,add]

theorem jsub (f g : V → V → ℝ) :
    a.J (fun x y => f x y - g x y) = a.J f - a.J g := by simp only [J,sub]

theorem jleft (r : ℝ) (f : V → V → ℝ) :
    a.J (fun x y => r*f x y) = r*a.J f := by simp only [J,left]

theorem jright (r : ℝ) (f : V → V → ℝ) :
    a.J (fun x y => f x y*r) = a.J f*r := by simp only [J,right]

theorem jnn {f : V → V → ℝ} (h : ∀ x y, 0 ≤ f x y) : 0 ≤ a.J f :=
  a.nnE fun x => a.nnE (h x)

theorem jrow (f : V → ℝ) : a.J (fun x _ => f x) = a.E f := by simp only [J,const]

theorem jcol (f : V → ℝ) : a.J (fun _ y => f y) = a.E f := a.const _

end Law

#print axioms Law.sq
#print axioms Law.commute
end Bounds934
