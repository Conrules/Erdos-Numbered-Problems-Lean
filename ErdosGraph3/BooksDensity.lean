import ErdosGraph3.BooksAsymptotic
import ErdosGraph3.BooksScale

/-!
# Transport between different graph orders

The normalized density tends to zero. Between m and n ≤ 2m, the
relative loss can be charged to the relative gap at n and a quadratic
term. For r = 2 the latter vanishes identically.
-/

noncomputable section
namespace Bounds600
open Filter Real
variable {m n r : ℕ} {b c : ℝ}

def den (n : ℕ) : ℝ := (n:ℝ)*(n+1)
def density (n r : ℕ) : ℝ := F n r / den n

theorem den_pos (hn : 0 < n) : 0 < den n := by unfold den; positivity

theorem density_pos (hr : 2 ≤ r) (hn : 36 ≤ n) : 0 < density n r := by
  have pn : 0 < n := by omega
  exact div_pos (lt_of_lt_of_le (by positivity) (behrend hn hr)) (den_pos pn)

theorem density_nonneg (n r : ℕ) : 0 ≤ density n r := by unfold density den; positivity

theorem den_density (r : ℕ) (hn : 0 < n) : den n*density n r = F n r :=
  mul_div_cancel₀ _ (den_pos hn).ne'

theorem density_small (hr : 2 ≤ r) (hc : 0 < c) :
    ∀ᶠ n in atTop, density n r < c := by
  filter_upwards [F_subquad hr hc, eventually_gt_atTop 0] with n h hn
  have p : (0:ℝ) < n := by positivity
  rw [density,div_lt_iff₀ (den_pos hn)]
  unfold den
  linarith only [h,mul_pos hc p]

def damage (m n r : ℕ) : ℝ := (loss r:ℝ) * ((n:ℝ)-m)^2 / den n

theorem damage_nonneg (m n r : ℕ) : 0 ≤ damage m n r := by
  unfold damage den
  positivity

@[simp] theorem damage_two (m n : ℕ) : damage m n 2 = 0 := by
  simp [damage, show loss 2 = 0 by decide]

theorem damage_bound {x : ℝ} (hm : 0 < m) (lo : m ≤ n)
    (hi : (n:ℝ)-m ≤ x*m) (r : ℕ) :
    damage m n r ≤ (loss r:ℝ)*x^2 := by
  have l : (m:ℝ) ≤ n := by exact_mod_cast lo
  have z : (m:ℝ)^2 ≤ den n := by
    unfold den
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  unfold damage
  rw [div_le_iff₀ (den_pos (hm.trans_le lo))]
  calc
    _ ≤ (loss r:ℝ)*(x*m)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr l) hi _) (Nat.cast_nonneg _)
    _ = (loss r:ℝ)*x^2*m^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left z (by positivity)

theorem transport (hm : 0 < m) (lo : m ≤ n) (hi : n ≤ 2*m)
    (hb : 0 ≤ b) (small : (gap n r:ℝ) ≤ b * F n r) :
    (1-damage m n r-b)*density m r ≤ density n r := by
  have hn := hm.trans_le lo
  have tr := scale_transfer r (show n-m ≤ m by omega)
  rw [Nat.add_sub_of_le lo,← add_gap] at tr
  have cast := (Nat.cast_le (α := ℝ)).mpr tr
  push_cast [Nat.cast_sub lo] at cast
  have h : den n*F m r ≤ (loss r:ℝ)*((n:ℝ)-m)^2*F m r +
      den m*((F n r:ℝ)+b*F n r) := by
    exact cast.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl small) (den_pos hm).le))
  rw [← den_density r hm,← den_density r hn] at h
  have d : damage m n r * den n = (loss r:ℝ)*((n:ℝ)-m)^2 :=
    div_mul_cancel₀ _ (den_pos hn).ne'
  rw [← d] at h
  have y : density m r ≤ damage m n r*density m r + (1+b)*density n r := by
    apply le_of_mul_le_mul_left _ (mul_pos (den_pos hm) (den_pos hn))
    linarith only [h]
  rcases le_total (density n r) (density m r) with le | ge
  · linarith only [y,mul_le_mul_of_nonneg_left le hb]
  · exact (mul_le_of_le_one_left (density_nonneg _ _)
      (by linarith only [damage_nonneg m n r,hb])).trans ge

#print axioms transport
end Bounds600
