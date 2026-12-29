import ErdosGraph3.FourLayerSeven

/-!
# An asymptotic lower bound for ten edges on seven vertices

For every real c below 3/4 the minimum of the fixed
extremal numbers is eventually at least c n√n.
The size threshold can depend on c.
-/

noncomputable section
namespace Bounds766.Layers
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open Filter
variable {n p : ℕ} {c C : ℝ}

lemma ratio (h : 0 < c) (v : c < 3/4) : ∃ C : ℝ, 1/2 < C ∧ 8*c*C < 3 := by
  have pos : 0 < 8*c := by positivity
  have a : 1/2 < 3/(8*c) := (lt_div_iff₀ pos).mpr (by linarith)
  obtain ⟨C,u,w⟩ := exists_between a
  exact ⟨C,u,by linarith only [(lt_div_iff₀ pos).mp w]⟩

lemma comparison (h : 0 < c) (large : 6 ≤ (3-8*c*C)*(n:ℝ))
    (pos : 0 < p) (u : (p:ℝ) < C*Real.sqrt n)
    (b : 3*(n:ℝ)*(n-2) ≤ 8*(p:ℝ)*(minExtremalNumber n 7 10).toNat) :
    c*n*Real.sqrt n ≤ (minExtremalNumber n 7 10).toNat := by
  have g : (0:ℝ) < p := by exact_mod_cast pos
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8*p by positivity)
  have s := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  linarith only [b,mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right u.le (show 0 ≤ c*n*Real.sqrt n by positivity),
    congrArg (fun x : ℝ => c*C*n*x) s]

theorem erdos_766_ten_lower (v : c < 3/4) :
    ∀ᶠ n : ℕ in atTop, c*n*Real.sqrt n ≤ (minExtremalNumber n 7 10).toNat := by
  rcases lt_or_ge 0 c with pos|nonpos
  · obtain ⟨C,u,w⟩ := ratio pos v
    have d : 0 < 3-8*c*C := by linarith
    have t : Tendsto (fun n : ℕ => (3-8*c*C)*(n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop d
    filter_upwards [eventually_ge_atTop (1250:ℕ),t.eventually (eventually_ge_atTop 6),
      PrimeWindow.three_mod_four (by norm_num) u] with n hn large s
    obtain ⟨p,pr,m,k,l⟩ := s
    have fit := above_half k
    have bp : 17 ≤ p := by
      by_contra! bad
      have := Nat.pow_le_pow_left (show p ≤ 16 by omega) 2
      omega
    exact comparison pos large pr.pos l
      (erdos_766_four_thin pr bp m (by omega) fit)
  exact Eventually.of_forall fun n => le_trans
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg nonpos (Nat.cast_nonneg (α := ℝ) n))
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)

#print axioms erdos_766_ten_lower
end Bounds766.Layers
