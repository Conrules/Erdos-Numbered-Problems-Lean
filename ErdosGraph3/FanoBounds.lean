import ErdosGraph3.FanoFree
import ErdosGraph3.MinusEdgeQuadratic
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity

/-!
# Matching leading coefficients for K₃,₃ minus an edge

For the simple graph in the construction the number
of edges is exactly 2p(7p²-1). Sampling n vertices therefore
gives the particularly simple lower bound 2n(n-1)/(7p).
The upper estimate holds for all orders.
-/

noncomputable section
namespace Bounds766.Fano
open Finset SimpleGraph Bounds766.Squares Bounds766.Missing
open Filter
open scoped Topology ENat
open scoped Classical

variable {n p : ℕ} {c C : ℝ}

lemma density {m n : ℕ} {H : SimpleGraph (Fin 6)} (u : 2 ≤ n) (v : n ≤ m) :
    (extremalNumber m H:ℝ)*n*((n:ℝ)-1) ≤
      (extremalNumber n H:ℝ)*m*((m:ℝ)-1) := by
  have d : (extremalNumber m H:ℝ)/(m.choose 2) ≤ (extremalNumber n H:ℝ)/(n.choose 2) :=
    antitoneOn_extremalNumber_div_choose_two H u (u.trans v) v
  have a : (0:ℝ) < m.choose 2 := by exact_mod_cast Nat.choose_pos (u.trans v)
  have b : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos u
  have e := (div_le_div_iff₀ a b).mp d
  rw [Nat.cast_choose_two,Nat.cast_choose_two] at e
  linarith only [e]

theorem sample (pr : p.Prime) (large : 1400 < p) (r : p % 840 = 839)
    (u : 2 ≤ n) (v : n ≤ 7*p^2) :
    2*(n:ℝ)*(n-1) ≤ 7*(p:ℝ)*extremalNumber n hole := by
  have b := construction pr large r
  have l : 14*(p:ℝ)^3 ≤ extremalNumber (7*p^2) hole + (2:ℝ)*p := by exact_mod_cast b
  have w := density (H := hole) u v
  push_cast at w l
  have h : (2:ℝ) ≤ n := by exact_mod_cast u
  have s : (n:ℝ) ≤ 7*(p:ℝ)^2 := by exact_mod_cast v
  have hp : (0:ℝ) < p := by exact_mod_cast pr.pos
  have z : 0 < 7*(p:ℝ)^2-1 := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (p:ℝ)*(7*(p:ℝ)^2-1) by positivity)
  have t := mul_le_mul_of_nonneg_right l (show 0 ≤ (n:ℝ)*(n-1) by
    have : 0 ≤ (n:ℝ)-1 := by linarith
    positivity)
  linarith only [t,w]

def lead := 2/Real.sqrt 7

lemma lead_pos : 0 < lead := by unfold lead; positivity

lemma lead_sq : lead^2 = 4/7 := by
  rw [lead,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem upper (n : ℕ) :
    (extremalNumber n hole:ℝ) ≤ lead*n*Real.sqrt n + 13/14*n := by
  let m : ℝ := extremalNumber n hole
  have e : 28*m^2 ≤ 16*(n:ℝ)^3+26*n*m := by
    unfold m
    exact_mod_cast extremal n
  let t := lead*n*Real.sqrt n
  have eq : 28*t^2 = 16*(n:ℝ)^3 := by
    rw [show t = lead*n*Real.sqrt n from rfl,mul_pow,mul_pow,lead_sq,
      Real.sq_sqrt (by positivity)]
    ring
  have ht : 0 ≤ t := by unfold t; have := lead_pos; positivity
  change m ≤ t + _
  by_contra! bad
  have z : 0 < m := by linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith only [e,eq,mul_lt_mul_of_pos_right bad z,
    mul_le_mul_of_nonneg_right bad.le ht,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ht]

#print axioms sample
#print axioms upper
end Bounds766.Fano
