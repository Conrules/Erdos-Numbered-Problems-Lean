import ErdosGraph3.CubeShapeLimit
import ErdosGraph3.CubeFlagsLine

/-!
# Two distinct supporting lines

The usual degree bound gives a line of slope 5/2. The
three-cube certificate gives one of slope 11/6. Both are
equalities for the limiting profile at three quarters.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

variable {m n d : ℕ} {f : Rules (Fin m)} {g : Rules (Fin n)}
  {i j : Fin n} {p q : ℝ}

open Bounds86.Dense

variable {H : Graph n} {η : ℝ}

theorem degree_model (b : Blind univ g) :
    3 * mass g ^ 2 - 2*n*mass g ≤ area g := by
  have u : mean g ^ 2 ≤ second g := (uniform _).sq _
  rw [mass,presence,area,faces b,wedges]
  linarith only [u,residue_sum_nn g]

theorem degree_line {s : ℝ} (hs : 1/3 ≤ s) (hp : p ≤ 1) :
    (6*s-2)*p - 3*s^2 ≤ profile p := by
  refine le_csInf (inhabited hp) ?_
  rintro q ⟨n,g,hn,b,w,t⟩
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < n^2)).mp
  have a := mul_le_mul_of_nonneg_left w
    (mul_nonneg (show 0 ≤ 6*s-2 by linarith only [hs]) (Nat.cast_nonneg (α := ℝ) n))
  linarith only [a,sq_nonneg (mass g - s*n),degree_model b,t]

theorem line_low (hp : p ≤ 1) : 11/6*p - 19/16 ≤ profile p := by
  refine le_csInf (inhabited hp) ?_
  rintro q ⟨n,g,hn,b,w,t⟩
  have a := Flags.paid Flags.Corner.represents Flags.Corner.valid hn b
  norm_num only [Nat.cast_ofNat] at a
  rw [mass,presence] at w
  unfold area at t
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < n^2)).mp
  linarith only [a,t,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) n)]

theorem line_high (hp : p ≤ 1) : 5/2*p - 27/16 ≤ profile p := by
  linarith only [degree_line (s := 3/4) (by norm_num) hp]

theorem contact : profile (3/4) = 3/16 := by
  rw [high le_rfl (by norm_num),curve]
  norm_num

theorem supporting {s : ℝ} (hs : 11/6 ≤ s) (fs : s ≤ 5/2) (hp : p ≤ 1) :
    profile (3/4) + s*(p-3/4) ≤ profile p := by
  rw [contact]
  rcases le_total p (3/4) with u|u
  · linarith only [line_low hp,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr u)]
  linarith only [line_high hp,mul_nonneg (sub_nonneg.mpr fs) (sub_nonneg.mpr u)]

end Shape

#print axioms Shape.degree_line
#print axioms Shape.line_low
#print axioms Shape.line_high
#print axioms Shape.contact
#print axioms Shape.supporting
end Bounds86
