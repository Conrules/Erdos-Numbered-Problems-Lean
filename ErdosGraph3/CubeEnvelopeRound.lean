import ErdosGraph3.CubeEnvelopeModel

/-!
# Interpolating the missing degree in the base block

Round the missing degree down, to keep the edge constraint.
The change in the red count is at most linear in m when the
recursion depth is fixed.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Envelope

open Bounds86.Chroma Bounds86.Shape

variable {m d r : ℕ} {x y s : ℝ}

theorem change {d z M : ℝ} (hd : 0 ≤ d) (a : d ≤ z) (b : z ≤ d+1) (e : z ≤ M) :
    (M-d)^2 ≤ (M-z)^2 + 2*M := by
  have t := mul_le_mul_of_nonneg_right
    (show z-d ≤ 1 by linarith only [b]) (show 0 ≤ (M-d)+(M-z) by linarith only [a,e])
  linarith only [t,a,hd]

theorem rounded {d z M : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (a : d ≤ z) (b : z ≤ d+1)
    (e : z ≤ M/2) :
    count s M d ≤ count s M z + (2*s^2+2*s)*M := by
  have u := change hd a b e
  have v := change hd a b (show z ≤ M by linarith only [a,hd,e])
  unfold count
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg s),mul_le_mul_of_nonneg_left v hs]

theorem target (hs : 0 < s) (x M : ℝ) :
    count s M ((1/2 - s*x)*M) =
      (2*x^2+((1/2+s*x)^2-1/2)/s^3)*(s^2*M)^2 := by
  unfold count
  field_simp
  ring

theorem finite (hm : 0 < m) (hs : s = 2^r) (l : 1/4 ≤ s*x) (u : s*x ≤ 1/2) :
    profile (1/2+x) * (s^2*m)^2 ≤
      (2*x^2+((1/2+s*x)^2-1/2)/s^3)*(s^2*m)^2 + (2*s^2+2*s)*m := by
  have sp : 0 < s := hs.symm ▸ (by positivity : (0:ℝ) < 2^r)
  let z := (1/2 - s*x)*m
  let d := ⌊z⌋₊
  have c : 0 ≤ z := mul_nonneg (sub_nonneg.mpr u) (Nat.cast_nonneg _)
  have a : (d:ℝ) ≤ z := Nat.floor_le c
  have b : z ≤ (d:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have w : z ≤ m/4 := by
    dsimp [z]
    linarith only [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) m)]
  have v : 4*d ≤ m := by
    exact_mod_cast (show 4*(d:ℝ) ≤ m by linarith only [a,w])
  have p : profile (1/2+x) * (s^2*m)^2 ≤ count s m d := by
    rw [hs]
    exact grid hm v r (by simpa only [← hs] using a)
  have e := rounded sp.le (Nat.cast_nonneg _) a b (show z ≤ m/2 by linarith only [w,c])
  unfold z at e
  rw [target sp] at e
  exact p.trans e

theorem dyadic (hs : s = 2^r) (l : 1/4 ≤ s*x) (u : s*x ≤ 1/2) :
    profile (1/2+x) ≤ 2*x^2+((1/2+s*x)^2-1/2)/s^3 := by
  by_contra! h
  let δ := (profile (1/2+x) - (2*x^2+((1/2+s*x)^2-1/2)/s^3))*s^4
  have sp : 0 < s := hs.symm ▸ (by positivity : (0:ℝ) < 2^r)
  have v : 0 < δ := mul_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt ((2*s^2+2*s)/δ)
  have t : 0 < m := by
    exact_mod_cast ((by positivity : (0:ℝ) ≤ (2*s^2+2*s)/δ).trans_lt hm)
  have e := mul_lt_mul_of_pos_right ((div_lt_iff₀ v).mp hm)
    (by positivity : (0:ℝ) < m)
  dsimp [δ] at e
  linarith only [e,Envelope.finite t hs l u]

end Envelope

#print axioms Envelope.change
#print axioms Envelope.rounded
#print axioms Envelope.target
#print axioms Envelope.finite
#print axioms Envelope.dyadic
end Bounds86
