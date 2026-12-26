import ErdosGraph3.BooksLong
import ErdosGraph3.BooksLogBlocks

/-!
# Wider intervals of large gaps, for each fixed r ≥ 2

For every p > 1 and C > 0 the starting points x such that
  gap(y,r) > C F(y,r) / (log x)^(2p)
simultaneously at every integer in [x,x + x/(log x)^p]
have divergent reciprocal sum. The width uses p instead of 2p.
-/

noncomputable section
namespace Bounds600
open Finset Filter Real
variable {r m x y : ℕ} {p C : ℝ}

theorem log_scale_start (p : ℝ) :
    ∀ᶠ m : ℕ in atTop, p ≤ log m :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop p

theorem short_intervals (hr : 2 ≤ r) (hp : 1 < p) (hc : 0 < C) :
    Rich (Strong r (fun x => C*unitLog p x ^ 2) (endpoint p)) := by
  let A : ℝ := 16*loss r+C
  have pa : 0 ≤ A := by unfold A; positivity
  have pp : 0 < p := zero_lt_one.trans hp
  have pos : ∀ i : ℕ, 0 ≤ 8*A*(unitLog p i/i) :=
    fun i => mul_nonneg (by positivity) (div_nonneg (unit_nonneg p i) (Nat.cast_nonneg _))
  refine harmonic_criterion hr (width p) _ _ (fun _ => by positivity) pos
    ((log_series hp).mul_left (8*A)) ?_
  filter_upwards [eventually_gt_atTop 1,log_scale_start p,unit_small pp,width_large p]
    with m hm big small large
  obtain ⟨len,lo⟩ := width_lower large
  refine ⟨len,fun i le => Nat.floor_mono (width_increases hm big le),?_⟩
  intro x hx y xy ye
  obtain ⟨cap,d⟩ := end_bound pp hm small hx ye
  have mx : m ≤ x := (Nat.le_add_right _ _).trans (mem_Ico.mp hx).1
  have bound := damage_bound (by omega : 0 < m) (mx.trans xy) d r
  have b := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (unit_nonneg p x) (unit_decreases pp hm mx) 2) hc.le
  refine ⟨cap,?_⟩
  rw [← mul_sum]
  calc
    _ ≤ A*unitLog p m ^ 2 := by unfold A; linarith only [b,bound]
    _ ≤ A*(8*∑ i ∈ block m (width p m), unitLog p i/i) :=
      mul_le_mul_of_nonneg_left (block_square hm big (width_small small) lo) pa
    _ = _ := by ring

theorem intervals_log (hr : 2 ≤ r) (hp : 1 < p) (hc : 0 < C) :
    Rich (fun x => ∀ y : ℕ, x ≤ y → (y:ℝ) ≤ x+x/(log x)^p →
      C*((threshold y r:ℝ)-1)/(log x)^(2*p) <
        (threshold y (r+1):ℝ)-threshold y r) := by
  apply (short_intervals hr hp hc).mono
  filter_upwards [eventually_gt_atTop 1] with x hx h
  intro y le hy
  have a : y-x ≤ width p x := by
    apply Nat.le_floor
    rw [Nat.cast_sub le,unitLog,← div_eq_mul_inv]
    linarith only [hy]
  have w := h y le (by unfold endpoint; omega)
  rw [gap_cast,F_cast] at w
  unfold unitLog at w
  have pl : 0 < log x := log_pos (by exact_mod_cast hx)
  rw [mul_comm (2:ℝ) p,rpow_mul pl.le,Real.rpow_two]
  convert w using 1
  ring

#print axioms intervals_log
end Bounds600
