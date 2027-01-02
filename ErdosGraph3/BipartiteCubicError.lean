import ErdosGraph3.BipartiteCubicSmall
import ErdosGraph3.BipartitePaletteError

/-!
# An explicit error interval for infinitely many colour counts

For any real c above three, the lower estimate k³−c k^{7/3}
holds along an unbounded sequence. The upper estimate holds
for every k at least twelve.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Bounds766.PrimeWindow Filter
open scoped Topology
variable {k n s q r p t : ℕ} {a b c d u v : ℝ}

open Moment (R forced ceiling)

open Bounds1158

lemma difference (p : 0 < r) (w : 3 < c) (e : (s:ℝ) ≤ c/3*scale r 3 1)
    (j : ((r+1)^2+1)*r < R (r+s) 3 3) :
    ((r+s:ℕ):ℝ)^3 - c*((r+s:ℕ):ℝ)^(7/3:ℝ) < R (r+s) 3 3 := by
  have d : 0 < c := by linarith
  have x : scale r 3 1 ≤ scale (r+s) 3 1 := by
    unfold scale
    exact Real.rpow_le_rpow (by positivity) (by simp) (by positivity)
  have y := e.trans (mul_le_mul_of_nonneg_left x (by positivity))
  have f : ((r+s:ℕ):ℝ)^(7/3:ℝ) = ((r+s:ℕ):ℝ)^2*scale (r+s) 3 1 := by
    rw [scale_one,show (7/3:ℝ) = ((2:ℕ):ℝ) + ((3:ℕ):ℝ)⁻¹ by norm_num,
      Real.rpow_add (by positivity),Real.rpow_natCast]
  rw [f,Nat.cast_add]
  have h : (((r:ℝ)+1)^2+1)*r < R (r+s) 3 3 := by exact_mod_cast j
  linarith only [h,mul_le_mul_of_nonneg_left y (sq_nonneg ((r:ℝ)+s)),
    sq_nonneg (r:ℝ),Nat.cast_nonneg (α:=ℝ) r,show 0 ≤ (r:ℝ)*s^2 by positivity,
    show 0 ≤ (s:ℝ)^3 by positivity]

theorem frequent (w : 3 < c) :
    ∃ᶠ k : ℕ in atTop, (k:ℝ)^3 - c*(k:ℝ)^(7/3:ℝ) < R k 3 3 := by
  obtain ⟨N,h⟩ := eventually_atTop.1 (recursive (by linarith : 1 < c/3))
  refine frequently_atTop.2 fun n => ?_
  obtain ⟨r,l,p⟩ := Palette.unbounded (t:=1) le_rfl (N+n+1)
  rw [one_mul] at p
  obtain ⟨s,e,j⟩ := h r (by omega) p
  exact ⟨r+s,by omega,difference (by omega) w e j⟩

theorem error_interval (w : 3 < c) :
    Set.Infinite {k : ℕ | (k:ℝ)^3 - c*(k:ℝ)^(7/3:ℝ) < R k 3 3 ∧
      R k 3 3 + 2*k ≤ k^3+3*k^2+13} := by
  intro f
  obtain ⟨N,b⟩ := f.bddAbove
  obtain ⟨k,i,j⟩ := frequently_atTop.1 (frequent w) (N+12)
  have z : k ≤ N := b (show k ∈ _ from ⟨j,upper (by omega)⟩)
  omega

#print axioms difference
#print axioms frequent
#print axioms error_interval
end Bounds558.Cubic
