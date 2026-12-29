import ErdosGraph3.JoinThetaMoments

/-!
# An additive error estimate for the number of oriented edges

If the main term v is exceeded, the inequality m ≥ v allows
one to compare mP, mQ and mDR with vT, wT and dT, respectively.
Therefore the two errors enter additively even at finite n.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

lemma recover {m R T P Q D v w d : ℝ}
    (p : 0 ≤ v) (q : 0 ≤ w) (j : 0 ≤ d)
    (pos : 0 < m → 0 < T)
    (full : T ≤ P+Q+D*R)
    (u : m^5*P^3 ≤ v^5*T^3)
    (e : m^4*Q^3 ≤ w^3*v*T^3)
    (b : D*(m^2*R) ≤ d*v*T) :
    m ≤ v+w+d := by
  rcases le_total m v with h|h
  · linarith only [h,q,j]
  by_cases g : 0 < m
  · have t := pos g
    have a : m*P ≤ v*T := by
      apply le_of_not_gt
      intro c
      have l := pow_lt_pow_left₀ c (by positivity) (by decide : 3 ≠ 0)
      have x := mul_lt_mul_of_pos_left l (pow_pos g 2)
      have y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h 2)
        (by positivity : 0 ≤ (v*T)^3)
      linarith only [x,y,u]
    have a' : m*Q ≤ w*T := by
      apply le_of_not_gt
      intro c
      have x := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ c (by positivity) (by decide : 3 ≠ 0)) g
      have y := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ w^3*T^3)
      linarith only [x,y,e]
    have a'' : m*(D*R) ≤ d*T := by
      apply (mul_le_mul_iff_right₀ g).mp
      linarith only [b,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ d*T)]
    apply (mul_le_mul_iff_left₀ t).mp
    linarith only [a,a',a'',mul_le_mul_of_nonneg_left full g.le]
  linarith only [g,p,q,j]

variable {n m K D R T P Q : ℕ} {v w d : ℝ}

theorem Moments.bound (h : Moments n m K D R T P Q) (p : 0 ≤ v) (q : 0 ≤ w) (j : 0 ≤ d)
    (u : (K:ℝ)*n^8 ≤ v^5) (e : 64*(K:ℝ)*n^6 ≤ w^3*v) (l : (D:ℝ)*n^3 ≤ d*v) :
    (m:ℝ) ≤ v+w+d := by
  have a : (m:ℝ)^5*P^3 ≤ (K:ℝ)*n^8*T^3 := by exact_mod_cast h.principal
  have b : (m:ℝ)^4*Q^3 ≤ 64*(K:ℝ)*n^6*T^3 := by exact_mod_cast h.remainder
  have c : (m:ℝ)^2*R ≤ (n:ℝ)^3*T := by exact_mod_cast h.second
  have t : 0 < (m:ℝ) → 0 < (T:ℝ) := by
    intro g
    have w : 0 < m := by exact_mod_cast g
    have : 0 < n^4*T := lt_of_lt_of_le (by positivity) h.fourth
    by_contra! bad
    have v : T = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast bad)
    rw [v,mul_zero] at this
    omega
  refine recover (R := (R:ℝ)) (D := (D:ℝ)) (P := (P:ℝ)) (Q := (Q:ℝ)) p q j
    t (by exact_mod_cast h.full)
    (a.trans (mul_le_mul_of_nonneg_right u (by positivity)))
    (b.trans (mul_le_mul_of_nonneg_right e (by positivity))) ?_
  apply (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ (D:ℝ))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right l (by positivity)

#print axioms recover
#print axioms Moments.bound
end Bounds766.Join
