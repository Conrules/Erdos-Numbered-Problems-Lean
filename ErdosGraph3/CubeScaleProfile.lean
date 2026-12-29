import ErdosGraph3.CubeScaleRounding

/-!
# Quadratic scaling from the half-density point

Blowing up a model into a fraction t of the directions and
using parity elsewhere makes the excess above one half shrink
by t. The limiting square probability shrinks by at least t².
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Scale

open Bounds86.Shape Bounds86.Dense Bounds86.Sweep

variable {m n d k : ℕ} {f : Rules (Fin m)} {D : Plan m n d} {i j : Fin n}
  {p q t : ℝ}

theorem from_model (hm : 0 < m) (ht : 0 < t) (lt : t ≤ 1)
    (hp : 1/2 ≤ p) (b : Blind univ f) (u : p*m ≤ mass f) :
    profile (1/2+t*(p-1/2))*m^2 ≤ t^2*area f := by
  by_contra! h
  let v := profile (1/2+t*(p-1/2))*m^2 - t^2*area f
  have hv : 0 < v := sub_pos.mpr h
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*(m:ℝ)^2+m)/v)
  have w := finite hm (by omega : 2 ≤ k+2) ht lt hp b u
  have a : 2*(m:ℝ)^2 + m < ((k+2:ℕ):ℝ)*v :=
    (div_lt_iff₀ hv).mp (hk.trans_le (by exact_mod_cast (show k ≤ k+2 by omega)))
  have z := mul_lt_mul_of_pos_right a (by positivity : (0:ℝ) < (k+2:ℕ))
  dsimp [v] at z
  linarith only [z,w]

theorem dilate (ht : 0 ≤ t) (lt : t ≤ 1) (hp : 1/2 ≤ p) (fp : p ≤ 1) :
    profile (1/2+t*(p-1/2)) ≤ t^2*profile p := by
  rcases ht.eq_or_lt with rfl|h
  · rw [zero_mul,add_zero,Critical.at_half]
    simp
  apply (div_le_iff₀' (by positivity : 0 < t^2)).mp
  refine le_csInf (inhabited fp) ?_
  rintro q ⟨m,f,hm,b,u,w⟩
  apply (div_le_iff₀' (by positivity : 0 < t^2)).mpr
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < m^2)).mp
  rw [mul_assoc]
  exact (from_model hm h lt hp b u).trans (mul_le_mul_of_nonneg_left w (sq_nonneg _))

theorem compare (hp : 1/2 ≤ p) (e : p ≤ q) (hq : q ≤ 1) :
    profile p * (q-1/2)^2 ≤ profile q * (p-1/2)^2 := by
  rcases (hp.trans e).eq_or_lt with h|h
  · rw [← h,Critical.at_half,sub_self]
    norm_num
  have v := sub_pos.mpr h
  have u := dilate (div_nonneg (sub_nonneg.mpr hp) v.le)
    (by rw [div_le_iff₀ v]; linarith only [e] : (p-1/2)/(q-1/2) ≤ 1) h.le hq
  rw [div_mul_cancel₀ _ v.ne',add_sub_cancel,div_pow,div_mul_eq_mul_div] at u
  rw [mul_comm (profile q)]
  exact (le_div_iff₀ (by positivity)).mp u

theorem quadratic (hp : 1/2 ≤ p) (fp : p ≤ 3/4) :
    profile p ≤ 3*(p-1/2)^2 := by
  have w := Scale.compare hp fp (by norm_num)
  rw [contact] at w
  linarith only [w]

end Scale

#print axioms Scale.from_model
#print axioms Scale.dilate
#print axioms Scale.compare
#print axioms Scale.quadratic
end Bounds86
