import ErdosGraph3.RainbowSquareStep

/-!
# Iterating to a quadratic denominator

At normalized side sum t the denominator approaches
1 + t/2 − t²/12. The loss in the linear coefficient
halves at every step.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {X Y : Type} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A : Finset X} {B : Finset Y} {i j : Fin n}
  {g : ℝ → ℝ} {ε δ z : ℝ}

open Filter

def profile (δ t : ℝ) := (1/2 - δ)*t - t^2/12

lemma profile_range (p : 0 ≤ δ) (q : δ ≤ 1/4) : RegularValue (profile δ) := by
  intro t t₀ t₁
  unfold profile
  constructor
  · nlinarith only [t₀,mul_le_mul_of_nonneg_right t₁ t₀,mul_le_mul_of_nonneg_right q t₀]
  linarith only [t₁,mul_nonneg p t₀,sq_nonneg t]

lemma initial : Valid (profile (1/4)) := by
  apply trivial_rectangles.step (fun _ _ _ => ⟨le_rfl,zero_le_one⟩)
  intro a b _ ba _
  unfold advance profile
  linarith only [ba,sq_nonneg (a+b)]

lemma halve (p : 0 ≤ δ) (q : δ ≤ 1/4) (h : Valid (profile δ)) :
    Valid (profile (δ/2)) := by
  apply h.step (profile_range p q)
  intro a b hb hba _
  have ha := hb.trans hba
  have t := sub_nonneg.mpr hba
  unfold profile advance
  linarith only [mul_nonneg ha t,mul_nonneg p t,mul_nonneg p (mul_nonneg ha hb),
    mul_nonneg ha (sq_nonneg b)]

lemma repeated (k : ℕ) :
    Valid (profile ((1/2)^k / 4)) := by
  induction k with
  | zero => simpa using initial
  | succ k ih =>
    have h : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have m := halve (δ := (1/2)^k/4) (by positivity) (by linarith) ih
    rw [show (1/2:ℝ)^(k+1)/4 = (1/2)^k/4/2 by rw [pow_succ]; ring]
    exact m

theorem quadratic : Valid (profile 0) := by
  intro ε h
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one h (show (1/2:ℝ) < 1 by norm_num)
  filter_upwards [repeated k (ε/2) (by positivity),eventually_ge_atTop 1] with n u pn
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from pn)
  intro X Y R c t A B v
  have e := u t A B v
  let y := ((#A:ℝ)+#B)/n
  have hy : y ≤ 1 := (div_le_one p).mpr (by exact_mod_cast v)
  have r : weight R A B ≤ (n:ℝ)^2 := by
    refine (weight_le R A B).trans ?_
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (show #A ≤ n by omega) (show #B ≤ n by omega)
  have a : profile 0 y ≤ profile ((1/2)^k/4) y + ε/2 := by
    unfold profile
    linarith only [h,hk,mul_le_mul_of_nonneg_left hy (show 0 ≤ (1/2:ℝ)^k by positivity)]
  dsimp [y] at a
  linarith only [e,mul_le_mul_of_nonneg_right a (weight_nn R A B),
    mul_le_mul_of_nonneg_left r h.le]

#print axioms profile_range
#print axioms initial
#print axioms halve
#print axioms repeated
#print axioms quadratic
end Bounds810
