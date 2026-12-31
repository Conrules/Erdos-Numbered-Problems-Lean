import ErdosGraph3.RatioScaleLimits
import ErdosGraph3.RatioScaleLarge

/-!
# Convergence of one normalized sequence is equivalent to the other

Use two separate changes of scale instead of assuming any
regularity of the minimum product between consecutive orders.
-/

noncomputable section
namespace Bounds627.Scale
open Finset Real Filter Bounds627
open scoped Topology
open scoped Classical

variable {k m n i j : ℕ} {a b r s t w x y z ε : ℝ}

lemma small_grows : Tendsto small atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [negligible M,logs.eventually (eventually_gt_atTop 0)] with n i j
  have l := (le_div_iff₀ (by positivity : 0 < (log n)^4)).mpr i
  exact Nat.cast_le (α := ℝ) |>.mp (l.trans (Nat.le_ceil _))

lemma large_grows : Tendsto large atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0,logs.eventually_ge_atTop 2]
    with n i j l
  exact i.trans (large_order j l).1

theorem from_product (t : Tendsto prod atTop (𝓝 r)) : Tendsto chrom atTop (𝓝 r) := by
  have v := (error_zero.const_mul 2).add
    (((left_one.inv₀ one_ne_zero).pow 2).mul (t.comp small_grows))
  rw [mul_zero,inv_one,one_pow,one_mul,zero_add] at v
  refine t.squeeze' v ?_ ?_
  · exact (eventually_gt_atTop (0:ℕ)).mono fun _ j => lower j
  filter_upwards [eventually_gt_atTop 0,logs.eventually (eventually_gt_atTop 0),
    negligible 1,left_one.eventually (lt_mem_nhds zero_lt_one)] with n i j k l
  rw [one_mul] at k
  exact small_bound i j k l

theorem to_product (t : Tendsto chrom atTop (𝓝 r)) : Tendsto prod atTop (𝓝 r) := by
  have v := ((t.comp large_grows).div (right_one.pow 2) (by norm_num)).sub error_zero
  rw [one_pow,div_one,sub_zero] at v
  refine v.squeeze' t ?_ ?_
  · filter_upwards [eventually_gt_atTop 0,logs.eventually_ge_atTop 2,
      right_one.eventually (lt_mem_nhds zero_lt_one)] with n i j l
    exact sub_le_iff_le_add.mpr ((div_le_iff₀' (pow_pos l 2)).mpr (large_bound i j))
  exact (eventually_gt_atTop (0:ℕ)).mono fun _ j => lower j

theorem equivalence :
    Tendsto chrom atTop (𝓝 r) ↔ Tendsto prod atTop (𝓝 r) :=
  ⟨to_product,from_product⟩
#print axioms small_grows
#print axioms large_grows
#print axioms from_product
#print axioms to_product
#print axioms equivalence
end Bounds627.Scale
