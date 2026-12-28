import ErdosGraph3.SizeBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Weighted greedy packing for Erdős 567

A finite averaging argument. At each step we pick a point of positive
weight whose aggregate cost is no larger than the previous budget. There
is no appeal to concentration inequalities outside the formalization.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V}

structure Law (B : Finset V) where
  p : V → ℝ
  nonneg : ∀ z ∈ B, 0 ≤ p z
  total : ∑ z ∈ B, p z = 1

namespace Law

variable (P : Law B) {f g : V → ℝ}

def avg (P : Law B) (f : V → ℝ) : ℝ := ∑ z ∈ B, P.p z * f z

lemma mono (h : ∀ z ∈ B, f z ≤ g z) : P.avg f ≤ P.avg g :=
  sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (h z hz) (P.nonneg z hz))

lemma congr (h : ∀ z ∈ B, f z = g z) : P.avg f = P.avg g :=
  sum_congr rfl (fun z hZ => congrArg (P.p z * ·) (h z hZ))

@[simp] lemma constant (a : ℝ) : P.avg (fun _ => a) = a := by
  rw [avg, ← Finset.sum_mul,P.total,one_mul]

lemma le_const {a : ℝ} (h : ∀ z ∈ B, f z ≤ a) : P.avg f ≤ a :=
  (P.mono (g := fun _ => a) h).trans_eq (P.constant _)

lemma add (f g : V → ℝ) :
    P.avg (fun z => f z + g z) = P.avg f + P.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

lemma sub (f g : V → ℝ) :
    P.avg (fun z => f z - g z) = P.avg f - P.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma mul (a : ℝ) (f : V → ℝ) : P.avg (fun z => a * f z) = a * P.avg f := by
  simp only [avg,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma swap (A : Finset W) (g : V → W → ℝ) :
    P.avg (fun z => ∑ u ∈ A, g z u) = ∑ u ∈ A, P.avg (fun z => g z u) := by
  simp only [avg,Finset.mul_sum]
  exact sum_comm

lemma select {b : ℝ} (h : P.avg f ≤ b) : ∃ z ∈ B, 0 < P.p z ∧ f z ≤ b := by
  by_contra! bad
  have pos : ∃ z ∈ B, 0 < P.p z := by
    by_contra! q
    have a := sum_nonpos q
    rw [P.total] at a
    norm_num at a
  obtain ⟨x,hx,px⟩ := pos
  have t : P.avg (fun _ => b) < P.avg f := by
    apply sum_lt_sum
    · intro z hz
      rcases (P.nonneg z hz).eq_or_lt with e | p
      · rw [← e,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (bad z hz p).le p.le
    · exact ⟨x,hx,mul_lt_mul_of_pos_left (bad x hx px) px⟩
  rw [P.constant] at t
  exact t.not_ge h

end Law

#print axioms Law.swap
#print axioms Law.select
end Bounds567.Packing
