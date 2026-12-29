import ErdosGraph3.RareIterPrice

/-!
# Paying the reserve only on a second core

If t vertices have target degree greater than n/(3D), then
tn ≤ 6Dm. At the outer threshold X ≤ qF the ratio q/d is of
order 1/log r. This pays for both the factor log log r in dD/F
and a reserve of √(log r) on the t retained vertices.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {X r p q β u γ F D M n m t : ℝ} {d e : ℕ}

lemma Phase.iter_space (h : Phase X r q β d) (big : 1024 ≤ log r)
    (edges : 73728*m ≤ X) (lg : X ≤ q*F) (half : F ≤ 2*n)
    (dn : 0 ≤ D) (cap : 32*d*D ≤ F*log (log r)) (vol : t*n ≤ 6*D*m) :
    4*t*reserve r ≤ n := by
  have fp := pos_of_mul_pos_right (h.xp.trans_le lg) h.qp.le
  have np : 0 < n := by linarith only [fp,half]
  obtain ⟨a,_,_,b⟩ := reserve_bounds h big
  have mp := one_pos.trans_le a
  have v : 12288*t*n ≤ D*q*F := by
    linarith only [vol,mul_le_mul_of_nonneg_left (edges.trans lg) dn]
  apply le_of_mul_le_mul_right _ (mul_pos np h.lp)
  linarith only [mul_le_mul_of_nonneg_right v (mul_pos h.lp mp).le,
    congrArg (fun z => z * (F*D*reserve r)) h.price,
    mul_le_mul_of_nonneg_right cap (mul_pos fp mp).le,
    mul_le_mul_of_nonneg_left b (sq_nonneg F),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ fp.le half 2) h.lp.le,
    mul_pos (pow_pos np 2) h.lp]

lemma Phase.iter_room (h : Phase X r q β d) (big : 1024 ≤ log r)
    (lg : X ≤ q*F) (half : F ≤ 2*n) (un : n ≤ X)
    (dn : 0 ≤ D) (degree : D ≤ 6*√q) (cap : 32*d*D ≤ F*log (log r))
    {v : ℕ} (space : 4*(v:ℝ)*reserve r ≤ n) :
    Room n D 2 (reserve r) (48*log X) d v ∧ D^2 ≤ n*2 := by
  have fp := pos_of_mul_pos_right (h.xp.trans_le lg) h.qp.le
  have np : 0 < n := by linarith only [fp,half]
  have b : X ≤ 4*q*n := by
    linarith only [lg,mul_le_mul_of_nonneg_left half h.qp.le,h.xp]
  obtain ⟨_,step,square,risk,_⟩ := h.space (h.star b).1
  obtain ⟨a,u,e,_⟩ := reserve_bounds h big
  have mp := one_pos.trans_le a
  have ap : 1 ≤ 48*log X := by linarith only [h.log_bound]
  have qp := h.qp
  have p := one_pos.trans_le ap
  have rp := h.rp
  refine ⟨⟨a,ap,?_,space,?_,?_,?_⟩,?_⟩
  · have w : 16*(48*log X)*reserve r*D ≤ 16*(48*log X)*r^2*(6*√q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (u.trans (le_self_pow₀ h.one (by decide)))
        (by positivity)) degree dn (by positivity)
    exact w.trans step
  · rw [← Real.le_log_iff_exp_le mp,div_mul_eq_mul_div,div_le_iff₀ np]
    linarith only [cap,mul_le_mul_of_nonneg_right half (zero_le_one.trans (iter_one big)),
      congrArg (fun z => n*z) e,mul_pos np (one_pos.trans_le (iter_one big))]
  · apply le_trans _ risk
    have t := pow_le_pow_left₀ mp.le u 3
    linarith only [mul_le_mul_of_nonneg_left t
      (show 0 ≤ 64*(d:ℝ)*(48*log X) by positivity),
      mul_nonneg (show 0 ≤ 64*(d:ℝ)*(48*log X) by positivity) (pow_pos rp 3).le]
  · have l : 2 ≤ X := by linarith only [h.upper_order,one_le_pow₀ h.one (n := 120)]
    have t : (v:ℝ) ≤ X := by
      linarith only [space,un,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg v),h.xp]
    have z : n+1 ≤ X^2 := by nlinarith only [l,un]
    have g : X^3 ≤ exp (48*log X / 8) := by
      rw [← Real.log_le_iff_le_exp (pow_pos h.xp 3),log_pow]
      norm_num
      linarith only [ap]
    exact (mul_le_mul t z (by positivity) h.xp.le).trans
      ((show X*X^2 = X^3 by ring).le.trans g)
  exact (pow_le_pow_left₀ dn degree 2).trans
    ((le_mul_of_one_le_left (sq_nonneg _) h.one).trans square)

#print axioms Phase.iter_space
#print axioms Phase.iter_room
end Bounds567.Packing.Rare
