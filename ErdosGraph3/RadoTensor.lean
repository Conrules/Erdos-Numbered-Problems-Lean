import ErdosGraph3.RadoOverlap

/-!
# An entropy comparison on ordered pairs

The product law has total weight z². If the comparison weights
have total at most z and the log ratio admits a pointwise bound
with an intersection correction, keep that correction in the
summation. The estimate holds for any real pointwise costs r.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical

theorem tensor_compare {ι V : Type} (S : Finset ι) (B : Finset V)
    (F : ι → Finset V) (w r : ι → ℝ) (q : ι × ι → ℝ) (c : ℝ) {z a : ℝ}
    (sub : ∀ i ∈ S, F i ⊆ B) (hw : ∀ i ∈ S, 0 < w i)
    (hq : ∀ p ∈ S ×ˢ S, 0 < q p) (hz : 0 < z) (ha : 0 ≤ a)
    (sw : ∑ i ∈ S, w i = z) (sq : ∑ p ∈ S ×ˢ S, q p ≤ z)
    (cost : ∀ i ∈ S, ∀ j ∈ S,
      log (w i * w j) - log (q (i,j)) ≤ r i + r j - a * #(F i ∩ F j)) :
    z^2 * log z ≤ 2*z * (∑ i ∈ S, w i * r i) -
      a * (2*c * (∑ i ∈ S, w i * #(F i)) - c^2 * #B) := by
  let W : ι × ι → ℝ := fun p => w p.1 * w p.2
  have wp : ∀ p ∈ S ×ˢ S, 0 < W p :=
    fun _ hp => mul_pos (hw _ (mem_product.mp hp).1) (hw _ (mem_product.mp hp).2)
  have ws : ∑ p ∈ S ×ˢ S, W p = z^2 := by
    rw [sum_product, pow_two, ← sw, sum_mul_sum]
  have e := sum_le_sum (s := S ×ˢ S) fun p hp =>
    compare_term (wp p hp) (hq p hp) (pow_pos hz 2) hz
  rw [sum_add_distrib, ← sum_mul, ws, sum_add_distrib, sum_add_distrib,
    ← sum_mul, ws, ← mul_sum, log_pow, Nat.cast_ofNat] at e
  have qs := mul_le_mul_of_nonneg_left sq (show 0 ≤ z^2/z by positivity)
  rw [div_mul_cancel₀ _ hz.ne'] at qs
  have term (p : ι × ι) (hp : p ∈ S ×ˢ S) :
      W p * (log (W p) - log (q p)) ≤ (w p.1 * r p.1) * w p.2 +
      w p.1 * (w p.2 * r p.2) - a * (w p.1 * w p.2 * #(F p.1 ∩ F p.2)) := by
    have d := mul_le_mul_of_nonneg_left
      (cost p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2) (wp p hp).le
    unfold W at *
    linarith only [d]
  have t := sum_le_sum term
  have factor (f g : ι → ℝ) :
      ∑ p ∈ S ×ˢ S, f p.1 * g p.2 = (∑ i ∈ S, f i)*(∑ i ∈ S, g i) := by
    rw [sum_product, sum_mul_sum]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, factor (fun i => w i * r i) w,
    factor w (fun i => w i * r i), sw] at t
  have g := mul_le_mul_of_nonneg_left (overlap_bound F S w B sub c) ha
  linarith only [e, qs, t, g]

#print axioms tensor_compare
end Bounds112.HardCore
