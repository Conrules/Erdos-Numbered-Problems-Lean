import ErdosGraph3.BooksAsymptotic
import ErdosGraph3.BooksAverage

/-!
# The additive gap is unbounded for every fixed r ≥ 2

This is a subsequence result, not convergence to infinity.
The twin-clone argument also appears in Foundation-0/math0, where
the corresponding result takes the two asymptotic inputs as hypotheses.
Here both are proved. A positive quadratic surplus over the line c n
would propagate forever if no subsequent gap exceeded c.
-/

noncomputable section
namespace Bounds600
open Filter Real
variable {m n r : ℕ} {c d : ℝ}

theorem carry (hn : 0 < n) (small : (gap (n+1) r : ℝ) ≤ c)
    (high : c*n + d*n*(n+1) ≤ (F n r : ℝ)) :
    c*(n+1) + d*(n+1)*(n+2) ≤ (F (n+1) r : ℝ) := by
  have twin := twin_clone n r
  rw [← add_gap] at twin
  have h := (Nat.cast_le (α := ℝ)).mpr twin
  push_cast at h
  have p : (0:ℝ) < n := by positivity
  apply le_of_mul_le_mul_left _ p
  linarith only [h, mul_le_mul_of_nonneg_left small p.le,
    mul_le_mul_of_nonneg_left high (show (0:ℝ) ≤ n+2 by positivity)]

theorem later_gap (hr : 2 ≤ r) (hm : 0 < m) (h : c*m < (F m r : ℝ)) :
    ∃ n > m, c < (gap n r : ℝ) := by
  by_contra! bad
  let d := ((F m r:ℝ)-c*m) / ((m:ℝ)*(m+1))
  have pos : 0 < d := div_pos (sub_pos.mpr h) (by positivity)
  have prop : ∀ j ≥ m, c*j + d*j*(j+1) ≤ (F j r:ℝ) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      rw [mul_assoc d,show d*((m:ℝ)*(m+1)) = (F m r:ℝ)-c*m from
        div_mul_cancel₀ _ (by positivity)]
      linarith
    | succ j le ih =>
      push_cast
      have step := carry (hm.trans_le le) (bad (j+1) (by omega)) ih
      linarith only [step]
  -- Absorb the linear term by halving the quadratic comparison.
  have ev' : ∀ᶠ j : ℕ in atTop, -(2*c)/d ≤ (j:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨j,sj,mj,bj⟩ :=
    ((F_subquad hr (half_pos pos)).and ((eventually_ge_atTop m).and ev')).exists
  have jp : (0:ℝ) < j := by exact_mod_cast (hm.trans_le mj)
  linarith only [sj, prop j mj, mul_pos pos jp,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp bj) jp.le]

theorem superlinear (hr : 2 ≤ r) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c*n < (F n r:ℝ) := by
  have big : ∀ᶠ n : ℕ in atTop, exp 64 ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have bigger : ∀ᶠ n : ℕ in atTop, (32*c/3)^2 < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [big,bigger,eventually_ge_atTop 36] with n h g hn
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have l := (le_log_iff_exp_le p).mpr h
  have root := sq_sqrt (show 0 ≤ log n by linarith)
  have t : 4*√(log n) ≤ log n / 2 := by nlinarith
  have s : 32*c/3 < exp (log n/2) := by
    have eq : exp (log n/2)^2 = (n:ℝ) := by
      rw [sq,← exp_add,add_halves,exp_log p]
    nlinarith [exp_pos (log n/2)]
  have u : exp (log n/2) ≤ (n:ℝ)*exp (-4 * √(log n)) := by
    conv_rhs => lhs; rw [← exp_log p]
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  linarith only [behrend hn hr, mul_lt_mul_of_pos_right (s.trans_le u) p]

theorem gap_unbounded (hr : 2 ≤ r) (c : ℝ) (N : ℕ) :
    ∃ n > N, c < (gap n r:ℝ) := by
  obtain ⟨m,h,b⟩ := ((superlinear hr c).and (eventually_gt_atTop N)).exists
  obtain ⟨n,b',y⟩ := later_gap hr (Nat.zero_le N |>.trans_lt b) h
  exact ⟨n,b.trans b',y⟩

theorem gap_frequently (hr : 2 ≤ r) (c : ℝ) :
    ∃ᶠ n : ℕ in atTop, c < (threshold n (r+1):ℝ) - threshold n r := by
  rw [frequently_atTop]
  intro N
  obtain ⟨n,le,h⟩ := gap_unbounded hr c N
  have v : threshold n r ≤ threshold n (r+1) := by
    rw [threshold_eq,threshold_eq]
    exact Nat.succ_le_succ (F_mono n (Nat.le_succ _))
  exact ⟨n,le.le,by rw [← Nat.cast_sub v]; exact h⟩

#print axioms gap_frequently
end Bounds600
