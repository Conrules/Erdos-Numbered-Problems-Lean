import ErdosGraph3.BookDegreeAverage

/-!
# Bounds for the independence number in graphs with bounded book size

The sum of weights is a lower bound on the independence number.
The average degree can be used in place of the degree sequence,
rounding up to any positive integer.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

theorem bound (h : Book G S r) (g : Limited Gᶜ S k) : weight r G S ≤ k := by
  induction k generalizing S with
  | zero => simp [g.empty,weight]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with e|p
    · simp [e,weight]; positivity
    have q : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr p
    have a := average h
    have b : (∑ z ∈ S, weight r G (near Gᶜ S z)) ≤ ∑ _ ∈ S, (k:ℝ) := by
      refine sum_le_sum fun z i => ih (h.restrict (fun _ j => (mem_near.mp j).1))
        (g.drop (fun _ j => (mem_near.mp j).1) i fun _ j => (mem_near.mp j).2)
    rw [sum_const,nsmul_eq_mul] at b
    have t := le_of_mul_le_mul_left (a.trans b) q
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [t]

theorem jensen (r : ℕ) (p : 1 ≤ d)
    (q : ∑ x ∈ S, deg G S x ≤ #S*d) :
    #S * f r d ≤ weight r G S := by
  have t : (∑ x ∈ S, (f r d + ((d:ℝ)-deg G S x)*slope r d)) ≤ weight r G S :=
    sum_le_sum fun x _ => tangent r p (deg G S x)
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,
    sum_const,nsmul_eq_mul] at t
  have h : (∑ x ∈ S, (deg G S x:ℝ)) ≤ #S*(d:ℝ) := by exact_mod_cast q
  exact (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr h) (slope_nonneg r d))).trans t

theorem order (h : Book G S r) (g : Limited Gᶜ S k) (p : 1 ≤ d)
    (q : ∑ x ∈ S, deg G S x ≤ #S*d) : #S * f r d ≤ (k:ℝ) :=
  (jensen r p q).trans (bound h g)
#print axioms bound
#print axioms jensen
#print axioms order
end Bounds159.Weight
