import ErdosGraph3.BipartiteGap
import ErdosGraph3.BipartiteFour
import Mathlib.Tactic.IntervalCases

/-!
# The seven values just beyond 4k−16

Put m = k−1. In this strip 4m−11 ≤ t ≤ 4m−5. For m ≥ 24,
expanding in m−24 gives polynomials with nonnegative
coefficients in both cases of the border parameter.
-/

namespace Bounds558
open Extremal

set_option maxHeartbeats 4000000 in
theorem upper_band_arithmetic {m t b : ℕ} (hm : 24 ≤ m) (lo : 4*m ≤ t+11)
    (hi : t+5 ≤ 4*m) (hb : b ≤ 1) :
    Trace.Band ((t*m+1:ℕ):ℚ) t (↑(t-b:ℕ)) m := by
  let j := 4*m-t
  have hj : 5 ≤ j := by unfold j; omega
  have hJ : j ≤ 11 := by unfold j; omega
  let u : ℚ := (m:ℚ)-24
  have hu : 0 ≤ u := sub_nonneg.mpr (by exact_mod_cast hm)
  have mv : (m:ℚ) = u + 24 := by unfold u; ring
  have tv : (t:ℚ) = 4*(m:ℚ)-j := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show t+j = 4*m by unfold j; omega)
  rw [Nat.cast_sub (by omega : b ≤ t)]
  push_cast
  rw [tv,mv]
  interval_cases b <;> interval_cases j <;>
    unfold Trace.Band Trace.gap <;>
    refine ⟨?_, sub_nonneg.mp ?_, sub_nonneg.mp ?_, ?_⟩ <;>
    ring_nf <;> positivity

open scoped Classical in
theorem Extremal.Frame.band {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m t b : ℕ} {H : Finset V} (w : Frame G m t b H)
    (hm : 24 ≤ m) (lo : 4*m ≤ t+11) (hi : t+5 ≤ 4*m)
    (irr : ¬ IsSquare (t*m+1)) : False := by
  obtain ⟨P,a⟩ := w.stage irr
  have out : ∀ i ∈ highs H, i ∉ lows H := by
    intro i hi
    obtain ⟨j,g,rfl⟩ := Finset.mem_image.mp hi
    simpa [lows] using g
  exact a.impossible_band (border_nn _ _ _ _) w.residue_sign (border_int _ _ _ _)
    out w.hit_border (by exact_mod_cast w.count_high) (upper_band_arithmetic hm lo hi w.extra)

theorem upper_wide {k t : ℕ} (hk : 25 ≤ k) (ht : 1 ≤ t)
    (range : t+9 ≤ 4*k) (irr : ¬ IsSquare (t*(k-1)+1)) :
    Forces k 2 (t+1) (t*k^2+k) := by
  by_cases h : t+16 ≤ 4*k
  · exact upper_four (by omega) ht h irr
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [show t*(m+1)^2+(m+1) = size m t by unfold size top; ring]
  apply uniform (by omega) (by omega)
  intro G _ q
  obtain ⟨H,b,w⟩ := q.frame
  exact w.band (by omega) (by omega) (by omega) irr

#print axioms upper_band_arithmetic
#print axioms upper_wide
end Bounds558
