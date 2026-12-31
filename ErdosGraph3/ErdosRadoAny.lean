import ErdosGraph3.ErdosRadoSlope

/-!
# Erdős 564 is necessary for even one case of Erdős 562

For fixed uniformities at least three, existence of a single
case with the conjectured growth is equivalent to the triple
lower bound. Thus a negative answer for triples would rule out
the proposed order in every such uniformity.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

open Filter Real Topology
variable {i j k m n r : ℕ} {x y a b d : ℝ}

open Asymptotics

theorem double_iff_slope : Double ↔ Slope 3 := by
  have q := log_pos (show (1:ℝ) < 2 by norm_num)
  constructor
  · rintro ⟨c,h,w⟩
    have p : 0 < c*log 2/2 := by positivity
    refine ⟨_,p,?_⟩
    filter_upwards [w,absorb p (-log (log 2)),eventually_gt_atTop (1:ℕ)] with k u j i
    linarith only [(double_iff i _).mp u,j]
  rintro ⟨c,h,w⟩
  refine ⟨(c/2)/log 2,by positivity,?_⟩
  filter_upwards [w,absorb (half_pos h) (log (log 2)),eventually_gt_atTop (1:ℕ)] with k u j i
  apply (double_iff i _).mpr
  rw [mul_right_comm,div_mul_cancel₀ _ q.ne']
  linarith only [u,j]

theorem necessary (p : 3 ≤ r) (h : Slope r) : Double := by
  obtain ⟨c,t,u⟩ := h
  apply double_iff_slope.mpr
  refine ⟨_,half_pos t,?_⟩
  filter_upwards [u,transfer p zero_lt_one,absorb (half_pos t) (log 3+1)] with k v i j
  linarith only [v,i,j]

theorem any_iff :
    (∃ r ≥ 3, (fun k => log^[r-1] (R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) ↔
    (∃ c > (0:ℝ), ∀ᶠ k : ℕ in atTop, (2:ℝ)^(2:ℝ)^(c*k) ≤ R 3 k) := by
  constructor
  · rintro ⟨r,p,h⟩
    exact necessary p ((theta_iff p).mp h)
  intro h
  exact ⟨3,le_rfl,(theta_iff le_rfl).mpr (double_iff_slope.mp h)⟩

theorem negative (h : ¬ Double) (p : 3 ≤ r) :
    ¬ ((fun k => log^[r-1] (R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) :=
  fun v => h (necessary p ((theta_iff p).mp v))

#print axioms double_iff_slope
#print axioms necessary
#print axioms any_iff
#print axioms negative
end Bounds562.Rado
