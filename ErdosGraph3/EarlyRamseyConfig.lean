import ErdosGraph3.EarlyRamseyPrefix

/-!
# Moving the starting radius up one level

The terminal law must allow conditioning on the small
reservoirs used by the ordered selection. Give it one full
radius multiplier. The number of visited levels controls the
other shifts.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {s i j n q C N t : ℕ} {L R D H : ℝ} {P : Plan s L}

structure Config (C s j n t : ℕ) : Prop where
  top : n = 2^(j+s)
  nontrivial : 1 ≤ j
  large : 2 ≤ n
  steps : s+1 ≤ n
  wide : width C ≤ n
  shift : (100*n*n^s)^10 ≤ t
  terminal : limit (n^s) (2^j) n ≤ t

lemma Config.margin (v : Config C s j n t) : 100*n*n^s ≤ t := by
  have np := v.large
  have a := Nat.pow_le_pow_right (show 0 < 100*n*n^s by positivity) (show 1 ≤ 10 by decide)
  rw [pow_one] at a
  exact a.trans v.shift

lemma Config.big (v : Config C s j n t) : 100 ≤ t ∧ n ≤ t := by
  have np := v.large
  have b : 100*n ≤ t := (Nat.le_mul_of_pos_right _ (by positivity)).trans v.margin
  omega

lemma Config.high (v : Config C s j n t) : (t:ℝ) ≤ depth C n t s :=
  depth_t (by have := v.large; omega) (by have := v.big; omega)

lemma Config.cost (v : Config C s j n t) : 100 ≤ depth C n t s :=
  le_trans (by exact_mod_cast v.big.1 : (100:ℝ) ≤ t) v.high

lemma Config.small (v : Config C s j n t) : s*((n:ℝ)^s*err t) ≤ 1/4 := by
  have b : (100:ℝ) ≤ t := by exact_mod_cast v.big.1
  have a : 100*(n:ℝ)*(n:ℝ)^s ≤ (t:ℝ) := by exact_mod_cast v.margin
  have c : (s:ℝ) ≤ n := by exact_mod_cast (show s ≤ n by have := v.steps; omega)
  have l := mul_le_mul_of_nonneg_right c (show 0 ≤ (n:ℝ)^s by positivity)
  have j : (100:ℝ)*t ≤ (100*t:ℝ)^100 := by
    simpa using pow_le_pow_right₀ (by linarith only [b] : (1:ℝ) ≤ 100*t) (show 1 ≤ 100 by decide)
  rw [←mul_assoc,err,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [a,b,l,j]

lemma Config.move (v : Config C s j n t) (i : ℕ) :
    let D := depth C n t s
    radius C D (i+1) + changeCost C t D (height C t D) (radius C D (s+1))
      (radius C D (i+1)) ≤ radius C D (i+1+1) :=
  radius_step v.cost v.high
    ((Nat.cast_le.mpr (v.steps.trans v.big.2)).trans v.high)
    ((Nat.cast_le.mpr (v.wide.trans v.big.2)).trans v.high) (i+1)

lemma Config.error (v : Config C s j n t) (e : i < s) {p : ℕ} (l : p ≤ j+s) :
    depth C n t i + ((2:ℝ)^p)^2 * cap C t (depth C n t s) + log 2 ≤
      height C t (depth C n t s) := by
  have k : (2:ℝ)^p ≤ t := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) l).trans (v.top ▸ v.big.2 : 2^(j+s) ≤ t)
  have d := v.cost
  have h : 0 ≤ cap C t (depth C n t s) := by unfold cap; positivity
  unfold height
  rw [add_comm ((t:ℝ)^2 * _)]
  exact add_le_add (add_le_add (depth_incr (by have := v.large; omega) e.le)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) k 2) h)) le_rfl

#print axioms Config.small
#print axioms Config.move
#print axioms Config.error
end Bounds562.Early
