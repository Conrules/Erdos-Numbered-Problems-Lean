import ErdosGraph3.ShortJumpHost
import ErdosGraph3.JoinThetaFixed

/-!
# A numerical comparison across the 13-to-14 edge step

Set x to the fifteenth root of n. For x≥4 the two constants
in the comparison are 51/50 and 51/200. In particular the
bound for thirteen edges allows the full one-edge shift
before multiplication by the desired factor.
-/

noncomputable section
namespace Bounds766.Sampling
open Finset SimpleGraph Bounds766.Growth
open scoped Classical

variable {k l n m p r a b : ℕ}

variable {x : ℝ}

lemma upper_raw (hx : 0 ≤ x) (h : x^15 = n) :
    2*(fixed n 8 13:ℝ) ≤ 1149/1000*x^24 + 49/10*x^22 + 37*x^21 := by
  obtain ⟨G,f,q,_⟩ := Join.witness n (t := 2) (j := 0) (k := 8) (l := 13)
    (by decide) (by decide)
  have z := Join.moments (by decide : 0 < 2) f
  rw [Fintype.card_fin,show Join.coeff 2 = 2 by decide,
    show Join.linear 2 0 = 42 by decide] at z
  have w : 2*(fixed n 8 13:ℝ) ≤ ((2*G.edgeSet.ncard:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 q
  apply w.trans
  apply z.bound (by positivity) (by positivity) (by positivity)
  · rw [← h]
    push_cast
    linarith only [pow_nonneg hx 120]
  · rw [← h]
    push_cast
    linarith only [pow_nonneg hx 90]
  rw [← h]
  push_cast
  linarith only [pow_nonneg hx 45]

theorem upper_thirteen (hx : 4 ≤ x) (h : x^15 = n) :
    (fixed n 8 13:ℝ)+1 ≤ 51/50*x^24 := by
  have hz : 0 ≤ x := by linarith
  have a : 16*x^22 ≤ x^24 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx 2)
      (pow_nonneg hz 22)]
  have b : 64*x^21 ≤ x^24 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx 3)
      (pow_nonneg hz 21)]
  linarith only [upper_raw hz h,a,b,pow_le_pow_left₀ (by norm_num) hx 24]

lemma lower_scaled (hx : 4 ≤ x) (h : x^15 = n) :
    51/200*x^25 < (best n 8 14:ℝ) := by
  have hz : 0 < x := by linarith
  have g : 3000000 ≤ n := by
    have u : (3000000:ℝ) ≤ n := (le_trans (by norm_num : (3000000:ℝ) ≤ 4^15)
      (pow_le_pow_left₀ (by norm_num) hx 15)).trans_eq h
    exact_mod_cast u
  have e : (n:ℝ)^5 ≤ 60*(best n 8 14:ℝ)^3 := by exact_mod_cast lower_fourteen g
  rw [← h] at e
  by_contra! c
  linarith only [e,pow_le_pow_left₀ (by positivity) c 3,pow_pos hz 75]

theorem scaled (hc : 0 < a) (h : (4*a)^15 ≤ n) :
    a*(fixed n 8 13+1) < best n 8 14 := by
  let x := (n:ℝ)^((↑(15:ℕ):ℝ)⁻¹)
  have z : x^15 = n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide)
  have e : 4*(a:ℝ) ≤ x := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by unfold x; positivity) (by decide : 15 ≠ 0)).mp
    rw [z]
    exact_mod_cast h
  have hx : 4 ≤ x := (show 4 ≤ 4*(a:ℝ) by exact_mod_cast (show 4 ≤ 4*a by omega)).trans e
  have w : (a:ℝ)*((fixed n 8 13:ℝ)+1) ≤ 51/200*x^25 := by
    linarith only [mul_le_mul_of_nonneg_left (upper_thirteen hx z) (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_right e (show 0 ≤ x^24 by positivity)]
  exact_mod_cast w.trans_lt (lower_scaled hx z)

#print axioms upper_thirteen
#print axioms lower_scaled
#print axioms scaled
end Bounds766.Sampling
