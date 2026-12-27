import ErdosGraph3.OddPotential

/-!
# A larger discount in the reciprocal sampling argument

The normalised squared amplitudes lie in [0,1]. For the reward
3u/4−u²/2 a cubic majorant of its exponential gives a loss
of at least 13ρ/35 per centre, up to an absolute endpoint term.
-/

namespace Bounds609.Sharp
open Real Finset
noncomputable section

def reward (u : ℝ) := 3*u/4 - u^2/2
def factor (ρ j : ℝ) := if ρ ≤ j then exp (reward ((ρ/j)^2)) else 0

theorem factor_nonneg (ρ j : ℝ) : 0 ≤ factor ρ j := by
  unfold factor
  split
  · exact (exp_pos _).le
  · exact le_rfl

theorem reward_exp {u : ℝ} (h : 0 ≤ u) (hu : u ≤ 1) :
    exp (reward u) ≤ 1 + (3*u/4 - 7*u^2/32 - 49*u^3/200) := by
  have hm (n : ℕ) : u^(n+1) ≤ u^n := pow_le_pow_of_le_one h hu (Nat.le_succ n)
  have h1 : u^2 ≤ u := by simpa using hm 1
  have h2 : u^3 ≤ u^2 := hm 2
  have h3 : u^4 ≤ u^3 := hm 3
  have h4 : u^5 ≤ u^4 := hm 4
  have hz : 0 ≤ 3*u/4 - 7*u^2/32 - 49*u^3/200 := by linarith only [h,h1,h2]
  rw [← Real.le_log_iff_exp_le (by linarith)]
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hz)
  rw [le_div_iff₀ (by linarith)]
  unfold reward
  linarith only [h3, h4, pow_nonneg h 3]

private theorem tangent {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    1 + (n:ℝ)*(r-1) ≤ r^n := by
  simpa only [add_sub_cancel] using one_add_mul_le_pow (show -2 ≤ r-1 by linarith) n

private theorem coeff {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    0 ≤ 3*r/4 - 7*r^3/96 - 49*r^5/1000 ∧
    3*r/4 - 7*r^3/96 - 49*r^5/1000 ≤ 22/35 := by
  have h3 : r^3 ≤ r := by simpa using pow_le_pow_of_le_one hr hu (show 1 ≤ 3 by decide)
  have h5 : r^5 ≤ r := by simpa using pow_le_pow_of_le_one hr hu (show 1 ≤ 5 by decide)
  constructor
  · linarith
  · have a := tangent hr 3
    have b := tangent hr 5
    norm_num at a b
    linarith

def tail (ρ j : ℝ) := 3/4 * (ρ^2/j + (ρ/j)^2) -
  7/96 * (ρ^4 / j^3) - 49/1000 * (ρ^6 / j^5)

theorem tail_bound {j ρ : ℝ} (hj : 0 < j) (hr : 0 ≤ ρ) (hu : ρ ≤ j) :
    0 ≤ tail ρ j ∧ tail ρ j ≤ j + 3/4 - 13*ρ/35 := by
  have h1 : ρ/j ≤ 1 := (div_le_one hj).mpr hu
  have h2 : 0 ≤ ρ/j := by positivity
  obtain ⟨a,b⟩ := coeff h2 h1
  rw [show tail ρ j =
      ρ * (3*(ρ/j)/4 - 7*(ρ/j)^3/96 - 49*(ρ/j)^5/1000) + 3/4 * (ρ/j)^2 by
    unfold tail
    field_simp
    ring]
  constructor
  · exact add_nonneg (mul_nonneg hr a) (by positivity)
  · linarith only [hu,mul_le_mul_of_nonneg_left b hr,pow_le_one₀ h2 h1 (n := 2)]

private theorem inverse_step {j ρ : ℝ} (hj : 0 < j) (hr : 0 ≤ ρ) (n : ℕ) :
    ρ^(n+1)/j^n - ρ^(n+1)/(j+1)^n ≤ (n:ℝ)*(ρ/j)^(n+1) := by
  have h : 1 - (j/(j+1))^n ≤ n/j := by
    have a := tangent (r := j/(j+1)) (by positivity) n
    have b : (n:ℝ) * (1-j/(j+1)) ≤ n/j := by
      field_simp
      nlinarith
    linarith
  have q := mul_le_mul_of_nonneg_left h (show 0 ≤ ρ^(n+1)/j^n by positivity)
  rw [div_pow] at q
  rw [div_pow,pow_succ]
  field_simp at q ⊢
  rw [pow_succ j n]
  rw [pow_succ ρ n] at q
  linarith only [mul_le_mul_of_nonneg_right q (pow_nonneg hj.le n)]

theorem tail_step {j ρ : ℝ} (hj : 0 < j) (hr : 0 ≤ ρ) (hu : ρ ≤ j) :
    exp (reward ((ρ/j)^2)) ≤ 1 + (tail ρ j - tail ρ (j+1)) := by
  have hv : ρ^2/(j+1)+(ρ/(j+1))^2 ≤ ρ^2/j := by
    field_simp
    nlinarith [sq_nonneg ρ]
  have a := inverse_step hj hr 3
  have b := inverse_step hj hr 5
  norm_num at a b
  refine (reward_exp (sq_nonneg _) (pow_le_one₀ (by positivity) ((div_le_one hj).mpr hu))).trans ?_
  unfold tail
  linarith only [a,b,hv]

#print axioms tail_step
end
end Bounds609.Sharp
