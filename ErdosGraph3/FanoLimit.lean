import ErdosGraph3.FanoBounds
import ErdosGraph3.PrimeWindowIntervals

/-!
# The Turán density at scale n√n for K₃,₃ minus one edge

The seven-layer construction and the codegree comparison
have the same coefficient 2/√7. With the fixed-ratio
prime interval theorem this gives a limit over all orders.
For comparison, Shen's upper bounds are reported in Section 7 of
https://arxiv.org/abs/1306.5167 .
-/

noncomputable section
namespace Bounds766.Fano
open Finset SimpleGraph Bounds766.Squares Bounds766.Missing
open Filter
open scoped Topology ENat
open scoped Classical

variable {n p : ℕ} {c C : ℝ}

lemma above (w : lead/2*Real.sqrt n < (p:ℝ)) : n ≤ 7*p^2 := by
  have := lead_pos
  have t := pow_le_pow_left₀ (by positivity) w.le 2
  rw [mul_pow,div_pow,lead_sq,Real.sq_sqrt (by positivity)] at t
  exact_mod_cast (show (n:ℝ) ≤ 7*(p:ℝ)^2 by linarith only [t])

lemma window (h : 0 < c) (v : c < lead) :
    ∃ C : ℝ, lead/2 < C ∧ 7*c*C < 2 := by
  have s : 0 < 7*c := by positivity
  have t : lead/2 < 2/(7*c) := by
    apply (lt_div_iff₀ s).mpr
    linarith only [mul_lt_mul_of_pos_right v lead_pos,lead_sq]
  obtain ⟨C,u,w⟩ := exists_between t
  exact ⟨C,u,by linarith only [(lt_div_iff₀ s).mp w]⟩

lemma compare (pos : 0 < c) (hn : 2 ≤ (2-7*c*C)*(n:ℝ))
    (hp : 0 < p) (u : (p:ℝ) < C*Real.sqrt n)
    (v : 2*(n:ℝ)*(n-1) ≤ 7*(p:ℝ)*extremalNumber n hole) :
    c*n*Real.sqrt n ≤ extremalNumber n hole := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 7*p by positivity)
  linarith only [v,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right u.le (show 0 ≤ c*n*Real.sqrt n by positivity),
    congrArg (fun x : ℝ => c*C*n*x) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n))]

theorem lower (v : c < lead) :
    ∀ᶠ n : ℕ in atTop, c*n*Real.sqrt n ≤ extremalNumber n hole := by
  rcases lt_or_ge 0 c with pos|nonpos
  · obtain ⟨C,u,w⟩ := window pos v
    have d : 0 < 2-7*c*C := by linarith
    have t : Tendsto (fun n : ℕ => (2-7*c*C)*(n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop d
    have z : 0 < lead/2 := half_pos lead_pos
    filter_upwards [eventually_ge_atTop (14000000:ℕ),t.eventually (eventually_ge_atTop 2),
      PrimeWindow.primes_sqrt (q := 840) (b := 839) (by decide) (by decide) z u] with n h hn s
    obtain ⟨p,pr,m,k,l⟩ := s
    have f := above k
    have g : 1400 < p := by
      by_contra! b
      have := Nat.pow_le_pow_left b 2
      omega
    exact compare pos hn pr.pos l (sample pr g m (by omega) f)
  exact Eventually.of_forall fun n => le_trans
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg nonpos (Nat.cast_nonneg (α := ℝ) n))
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)

theorem hole_limit :
    Tendsto (fun n : ℕ => (extremalNumber n hole:ℝ)/(n*Real.sqrt n))
      atTop (𝓝 (2/Real.sqrt 7)) := by
  change Tendsto _ _ (𝓝 lead)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro c h
    obtain ⟨a,u,v⟩ := exists_between h
    filter_upwards [eventually_gt_atTop (0:ℕ),lower v] with n hn t
    apply lt_of_lt_of_le u
    rw [le_div_iff₀ (by positivity),← mul_assoc]
    exact t
  intro c h
  have t : Tendsto (fun n : ℕ => (c-lead)*Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by linarith)
  filter_upwards [eventually_gt_atTop (0:ℕ),t.eventually (eventually_gt_atTop 1)] with n hn s
  rw [div_lt_iff₀ (by positivity)]
  have p : (0:ℝ) < n := by exact_mod_cast hn
  linarith only [upper n,mul_lt_mul_of_pos_right s p,p]

#print axioms lower
#print axioms hole_limit
end Bounds766.Fano
