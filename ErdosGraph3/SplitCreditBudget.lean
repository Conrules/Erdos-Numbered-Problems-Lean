import ErdosGraph3.SplitCreditLocal

/-!
# Bounding all prefixes of a site history

Under the input scale inequality from (12.2) we use only
part of D. A site starting at nonpositive energy has energy
at most D/100 at every later stage, including a pending birth.
-/

noncomputable section
namespace Bounds562.Game.Site

variable {P : Cost} {x y z : State P} {A D : ℝ} {n : ℕ}

theorem width (P : Cost) (s : P.σ ≤ 1) (a : 0 ≤ A) :
    startValue P ≤ (P.t+1:ℝ)^2 * (P.ins + P.promo + A + 10) := by
  rw [expand]
  have h₁ := mul_le_mul_of_nonneg_left s
    (show 0 ≤ (P.t:ℝ)*(P.t+1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) P.t)
  have k : 0 ≤ ((P.t:ℝ)+1)*P.ins + (P.t^2+(P.t:ℝ)+1)*P.promo +
      (P.t+1:ℝ)^2*A + 9*(P.t:ℝ)^2 + 17*P.t + 9 := by
    have := P.ins_nonneg
    have := P.promo_nonneg
    positivity
  linarith only [h₁,h₂,k]

theorem budget (P : Cost) (s : P.σ ≤ 1) (a : 0 ≤ A)
    (b : 100*(P.t+1:ℝ)^2*(P.ins+P.promo+A+10) ≤ D) :
    startValue P ≤ D/100 := by
  linarith only [b,width P s a]

theorem energy_le (x : State P) : x.energy+1 ≤ potential x := by
  unfold potential
  have u := mul_nonneg (stock_room x) (reserve_pos P).le
  have v := mul_nonneg (role_room x) (value_pos P).le
  linarith only [u,v,(hold_range x).1]

theorem energy_bound (s : P.σ ≤ 1) (a : 0 ≤ A)
    (b : 100*(P.t+1:ℝ)^2*(P.ins+P.promo+A+10) ≤ D)
    (f : ℕ → State P) (e : (f 0).energy ≤ 0)
    (p : (f 0).pending = false)
    (h : ∀ i < n, Change (f (i+1)) (f i)) :
    (f n).energy + 1 + n * P.σ ≤ D/100 := by
  have q : potential (f 0) ≤ startValue P := by
    simp only [potential,startValue,hold,p,Bool.false_eq_true,↓reduceIte]
    linarith only [e,mul_nonneg (Nat.cast_nonneg (α := ℝ) (f 0).stock) (reserve_pos P).le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (f 0).roles) (value_pos P).le]
  have g : potential (f n) + n*P.σ ≤ startValue P := by
    induction n with
    | zero => simpa using q
    | succ n ih =>
      have j := ih fun i u => h i (Nat.lt_succ_of_lt u)
      rw [Nat.cast_succ]
      linarith only [j,(h n (Nat.lt_succ_self n)).decrease]
  linarith only [budget P s a b,g,energy_le (f n)]

#print axioms width
#print axioms budget
#print axioms energy_bound
end Bounds562.Game.Site
