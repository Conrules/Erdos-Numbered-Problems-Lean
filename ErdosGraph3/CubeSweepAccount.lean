import ErdosGraph3.CubeSweepCounter
import ErdosGraph3.CubeAveraging

/-!
# Paying left hits from actual squares

The left weight times the scale is at most the number of
earlier right hits. Each contributes an actual square in the
presence of a left hit. Since the two hit indicators at a pivot
are invariant on prefix orbits, projecting the weights preserves
their full expected charge.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {V : Type*} [LinearOrder V] {I B C x : Finset V}
  {f : Rules V} {i j a b : V}

variable {t : ℝ}

def pay (I : Finset V) (f : Rules V) (i : V) (p : Finset V → ℝ) (x : Finset V) :=
  p x * left I f i x + (1-p x)*right I f i x

theorem left_bound (h : SideSymmetric I f) (ht : 0 < t) (x : Finset V) :
    t*(∑ i ∈ I, ramp I f t (pre I i) x * left I f i x) ≤
      pairs (fun a b => ind (full f a b x)) I := by
  rw [mul_sum,pairs,sum_comm (s := I) (t := I)]
  apply sum_le_sum
  intro i hi
  have r : t * ramp I f t (pre I i) x ≤ hits I f (pre I i) x :=
    (le_div_iff₀' ht).mp (min_le_right _ _)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right r (ind_nn _)).trans ?_
  rw [hits,sum_mul]
  refine (sum_le_sum (fun a ha => paired h (mem_pre.mp ha).1 hi (mem_pre.mp ha).2 x)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ind_nn _

theorem pay_raw (h : SideSymmetric I f) (ht : 0 < t) (x : Finset V) :
    2*t*(∑ i ∈ I, pay I f i (ramp I f t (pre I i)) x) ≤
      2*pairs (fun a b => ind (full f a b x)) I + (t+1/2)^2 := by
  unfold pay
  rw [sum_add_distrib]
  linarith only [left_bound h ht x,right_bound I f ht x]

variable [Fintype V]

def charge (I : Finset V) (f : Rules V) (i : V) (p : Finset V → ℝ) :=
  (uniform V).E (pay I f i p)

theorem charge_project (h : SideSymmetric I f) (hi : i ∈ I) (p : Finset V → ℝ) :
    charge I f i (orbitMean (pre I i) p) = charge I f i p := by
  unfold charge pay
  simp only [sub_mul,one_mul,(uniform V).add,(uniform V).sub,
    orbit_inner p (left_fixed h hi),orbit_inner p (right_fixed h hi)]

theorem full_average (I : Finset V) (f : Rules V) :
    (uniform V).E (fun x => pairs (fun a b => ind (full f a b x)) I) =
      pairs (sqRate f) I := by
  unfold pairs
  rw [mean_sum I (fun a x => ∑ b ∈ I, ind (full f a b x))]
  exact sum_congr rfl fun a _ => mean_sum I (fun b x => ind (full f a b x))

theorem charges (h : SideSymmetric I f) (ht : 0 < t) :
    2*t*(∑ i ∈ I, charge I f i (avg (ramp I f t) (pre I i))) ≤
      2*pairs (sqRate f) I + (t+1/2)^2 := by
  have u := (uniform V).mono (pay_raw h ht)
  rw [(uniform V).left,(uniform V).add,(uniform V).left,full_average,(uniform V).const,
    mean_sum I (fun i => pay I f i (ramp I f t (pre I i)))] at u
  unfold avg
  rw [sum_congr rfl (fun i hi => charge_project h hi (ramp I f t (pre I i)))]
  exact u

end Sweep

#print axioms Sweep.left_bound
#print axioms Sweep.pay_raw
#print axioms Sweep.charge_project
#print axioms Sweep.charges
end Bounds86
