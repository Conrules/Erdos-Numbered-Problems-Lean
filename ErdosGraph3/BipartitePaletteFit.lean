import ErdosGraph3.BipartitePaletteWindow

/-!
# Fitting a second palette in a linear reserve

A second prime just above the square root of the colour
budget is enough for the orthogonal pairs. The primary
palette takes a prescribed proportion of the colours.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

open Bounds766.PrimeWindow Filter
open scoped Topology
variable {k n s q r p t : ℕ} {a b c d u v : ℝ}

theorem reserve (u : b < 1) :
    ∀ᶠ k : ℕ in atTop, ∃ s : ℕ, s.Prime ∧ k ≤ s^2 ∧ (s:ℝ) ≤ (1-b)*k := by
  have h := primes_sqrt (q := 1) (b := 1) (by decide) (by decide)
    (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2)
  have l : Tendsto (fun k : ℕ => (1-b)*√(k:ℝ)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.mpr u)
  filter_upwards [h,l.eventually_ge_atTop 2] with k w j
  obtain ⟨s,p,_,a,z⟩ := w
  rw [one_mul] at a
  have e := pow_le_pow_left₀ (sqrt_nonneg _) a.le 2
  rw [sq_sqrt (by positivity)] at e
  have i := mul_le_mul_of_nonneg_right j (sqrt_nonneg (k:ℝ))
  change 2*√(k:ℝ) ≤ (1-b)*√(k:ℝ)*√(k:ℝ) at i
  rw [mul_assoc,← sq,sq_sqrt (by positivity)] at i
  exact ⟨s,p,by exact_mod_cast e,z.le.trans i⟩

theorem fit (h : 1 ≤ t) (u : 0 < a) (v : a < b) (z : b < 1) :
    ∀ᶠ k : ℕ in atTop, ∃ r : ℕ,
      t*a*k < (t:ℝ)*r+1 ∧ Admits (r*(t*r+2)) k t := by
  filter_upwards [field_window h u v,reserve z] with k l g
  obtain ⟨r,p,e,j⟩ := l
  obtain ⟨s,w,d,f⟩ := g
  have b : r+s ≤ k := by
    exact_mod_cast (show (r:ℝ)+s ≤ k by linarith only [j,f])
  have i := grow p.isPrimePow h (square w.isPrimePow (n := r) (by omega) h)
  exact ⟨r,e,i.shrink le_rfl b le_rfl⟩

#print axioms reserve
#print axioms fit
end Bounds558.Palette
