import ErdosGraph3.BooksDensity

/-!
# An obstruction to transporting positive densities to infinity

A path of increasing orders cannot pay all its relative losses from
disjoint intervals of a convergent series. We never have to select an
infinite path. A finite induction reaches the region where density is
uniformly small.
-/

noncomputable section
namespace Bounds600
open Finset Filter Topology
variable {r : ℕ}

theorem no_path (hr : 2 ≤ r) (p : ℕ → ℝ)
    (level : ∀ᶠ m in atTop, 1/2 ≤ p m ∧ p m ≤ 1)
    (jump : ∀ᶠ m in atTop, ∃ n > m, p n*density m r ≤ p m*density n r) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((level.and jump).and (eventually_ge_atTop 36))
  let d := density N r
  have hd : 0 < d := density_pos hr (hN N le_rfl).2
  have reach : ∀ k : ℕ, ∃ m ≥ N, k ≤ m ∧ p m*d ≤ density m r := by
    intro k
    induction k with
    | zero =>
      exact ⟨N,le_rfl,Nat.zero_le _,mul_le_of_le_one_left hd.le (hN N le_rfl).1.1.2⟩
    | succ k ih =>
      obtain ⟨m,hm,hk,h⟩ := ih
      obtain ⟨⟨⟨l,_⟩,n,lt,step⟩,_⟩ := hN m hm
      have pm : 0 < p m := by linarith only [l]
      have pn : 0 ≤ p n := by linarith only [(hN n (hm.trans lt.le)).1.1.1]
      refine ⟨n,hm.trans lt.le,Nat.succ_le_of_lt (hk.trans_lt lt),?_⟩
      apply le_of_mul_le_mul_left _ pm
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left h pn).trans step
  obtain ⟨k,hk⟩ := eventually_atTop.mp (density_small hr (half_pos hd))
  obtain ⟨m,hm,hkm,h⟩ := reach k
  linarith only [h,hk m hkm,mul_le_mul_of_nonneg_right (hN m hm).1.1.1 hd.le]

theorem no_summable_path (hr : 2 ≤ r) (idx : ℕ → ℕ) (cofinal : ∀ m, m ≤ idx m)
    {f : ℕ → ℝ} (pos : ∀ i, 0 ≤ f i) (hf : Summable f)
    (jump : ∀ᶠ m in atTop, ∃ n > m, idx m ≤ idx n ∧
      (1-∑ i ∈ Ico (idx m) (idx n), f i)*density m r ≤ density n r) : False := by
  let p := fun m => 3/4 + (∑' i, f i) - ∑ i ∈ range (idx m), f i
  have ht : Tendsto idx atTop atTop := tendsto_atTop_mono cofinal tendsto_id
  have limit : Tendsto p atTop (𝓝 (3/4:ℝ)) := by
    have h := hf.hasSum.tendsto_sum_nat.comp ht
    simpa only [p,Function.comp_def,add_sub_cancel_right] using
      (tendsto_const_nhds (x := 3/4 + (∑' i, f i))).sub h
  have level : ∀ᶠ m in atTop, 1/2 ≤ p m ∧ p m ≤ 1 := by
    filter_upwards [limit.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 3/4)
      (by norm_num : (3:ℝ)/4 < 1))] with m h
    exact h
  apply no_path hr p level
  filter_upwards [jump,level] with m move h
  obtain ⟨n,lt,le,b⟩ := move
  refine ⟨n,lt,?_⟩
  let s := ∑ i ∈ Ico (idx m) (idx n), f i
  have ps : 0 ≤ s := sum_nonneg fun i _ => pos i
  have eq : p n = p m-s := by
    unfold p s
    rw [← sum_range_add_sum_Ico f le, sub_add_eq_sub_sub]
  have pw : p n ≤ p m*(1-s) := by
    linarith only [eq,mul_le_mul_of_nonneg_right h.2 ps]
  exact (mul_le_mul_of_nonneg_right pw (density_nonneg _ _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b (by linarith only [h.1]))

#print axioms no_summable_path
end Bounds600
