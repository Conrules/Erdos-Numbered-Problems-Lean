import ErdosGraph3.RadoTensor
import ErdosGraph3.RadoPairCost

/-!
# The one-sided estimate with an overlap correction

Apply the product comparison with the centring parameter δZ. The
quadratic error is absorbed into δ² Z log Z. The remaining saving
reduces the coefficient of the opposite-side mass by 2δ.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical

private theorem collect {z t u r δ l ma mb L W n : ℝ} (hz : 0 < z)
    (hr : r*(1+u) = t) (pd : δ ≤ 1+u) (size : r*n ≤ l) (width : r*W ≤ mb)
    (h : z^2*l ≤ 2*z*(L*ma + t*W) - r*(2*(δ*z)*W - (δ*z)^2*n)) :
    (1-δ^2)*z*l ≤ 2*L*ma + 2*(1+u-δ)*mb := by
  apply le_of_mul_le_mul_left _ hz
  rw [← hr] at h
  have e := mul_le_mul_of_nonneg_left size (sq_nonneg (δ*z))
  have f := mul_le_mul_of_nonneg_left width
    (mul_nonneg (show 0 ≤ 2*z by positivity) (sub_nonneg.mpr pd))
  linarith only [h,e,f]

variable {V : Type} {G : V → V → Prop} {A B : Finset V} {D t u δ : ℝ}

theorem pair_side (a : Sparse G A D) (b : Sparse G B D) (d : Disjoint A B)
    (hd : 0 ≤ D) (ht : 0 < t) (hu : (1+D)*t = u) (pd : δ ≤ 1+u) :
    (1-δ^2)*Z G (A ∪ B) t * log (Z G (A ∪ B) t) ≤
      2*log (2*(1+u))*mass G (A ∪ B) A t + 2*(1+u-δ)*mass G (A ∪ B) B t := by
  let v := 2*(1+u)
  let r := t/(1+u)
  have up : 0 < u := hu ▸ (show 0 < (1+D)*t by positivity)
  have vp : 0 < v := by unfold v; positivity
  have rp : 0 < r := by unfold r; positivity
  have hr : r*(1+u) = t := div_mul_cancel₀ _ (by positivity)
  have hp := Z_pos G (A ∪ B) ht
  have q (p : Finset V × Finset V) : 0 < twice G t v B p :=
    mul_pos (mul_pos (pow_pos (div_pos ht vp) _) (pow_pos (div_pos ht vp) _)) (Z_pos G _ ht)
  have e := tensor_compare (family G A) B (fun I => allowed G I B) (part G t B)
    (firstCost G t v B) (twice G t v B) (δ*Z G (A ∪ B) t)
    (fun _ _ => allowed_sub ..) (fun _ _ => part_pos G B _ ht) (fun p _ => q p)
    hp rp.le (part_Z G d t).symm (twice_le a d hd ht hu rfl)
    (fun I _ J _ => log_twice b I J hd ht vp hu hr)
  rw [width_cost G d] at e
  have l := (b.scale hd ht hu hr).trans (log_le_log (Z_pos G B ht)
    (Z_mono G (subset_union_right (s₁ := A)) ht))
  exact collect hp hr pd l (width_moment b d hd ht hu hr) e

#print axioms pair_side
end Bounds112.HardCore
