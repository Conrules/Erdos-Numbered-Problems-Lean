import ErdosGraph3.ChromaLocalUniform
import ErdosGraph3.ChromaTutteCritical

/-!
# Critical cores with logarithmic excess order

Apply the almost-complete bound on a critical induced
subgraph. The conclusion is uniform in the ambient graph.
The order in the exponent is that of the critical core.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

lemma missing (h : Critical G S k) (w : #S = k+1+t) :
    (#S).choose 2 ≤ mass G S + t*(t+1) := by
  have u := Separator.near_complete h w
  have z : #S - 1 = k+t := by omega
  rw [Nat.choose_two_right,z]
  rw [mul_assoc 2 t] at u
  omega

lemma cubic (p : 0 < a) : ∀ᶠ n : ℕ in atTop, (log n)^3 ≤ a*(n:ℝ) := by
  have b := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)).bound p
  filter_upwards [tendsto_natCast_atTop_atTop.eventually b,eventually_ge_atTop 6] with n h r
  have t : 0 ≤ log n := zero_le_one.trans (log_one r)
  simpa only [rpow_natCast,rpow_one,Real.norm_of_nonneg (by positivity : 0 ≤ (log n)^3),
    Real.norm_of_nonneg (Nat.cast_nonneg n)] using h

lemma slack (v : 0 ≤ a) (l : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (t:ℝ) ≤ a * log n →
      (↑(t*(t+1)):ℝ)*log n ≤ ε*n := by
  have p : 0 < (a+1)^2 := by positivity
  filter_upwards [eventually_ge_atTop 6,cubic (show 0 < ε/(a+1)^2 by positivity)] with n r h t w
  have b := log_one r
  have y : 0 ≤ log n := zero_le_one.trans b
  have g : (a+1)^2 * (log n)^3 ≤ ε * n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p] at h
    rwa [mul_comm]
  push_cast
  refine le_trans ?_ g
  rw [show (a+1)^2 * (log n)^3 = ((a+1)*log n)*((a+1)*log n)*log n by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by positivity)
    (by positivity)) y

theorem close (g : c < √2 / exp 1) (v : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Finset V) (k t : ℕ),
      Critical G S k → #S = n → n = k+1+t → (t:ℝ) ≤ a*log n →
      c*n*2^((n:ℝ)/2) < diagonalGraphRamsey G := by
  obtain ⟨ε,l,u⟩ := almost_complete g
  filter_upwards [u,slack v l] with n w b V _ G S k t h s r z
  subst n
  have j : G.induce (S : Set V) ⊑ G := ⟨Copy.induce _ _⟩
  exact lt_of_lt_of_le
    (w _ _ _ (by simp) (missing h r) (b t z)) (Nat.cast_le.mpr (mono j))

#print axioms missing
#print axioms cubic
#print axioms slack
#print axioms close
end Bounds87.Dense
