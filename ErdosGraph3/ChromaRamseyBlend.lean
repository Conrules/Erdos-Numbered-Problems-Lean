import ErdosGraph3.ChromaRamseyDensity

/-!
# Interpolating a density gain and a clique estimate

The base is the logarithmic first moment guarantee at
chromatic number k+1. If a dense vertex set gains linearly
in a clique deficit, a fixed fraction of the log gap from
the base to the diagonal Ramsey number is recovered.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

def baseLog (k : ℕ) := ((k:ℝ)/2-1/(k+1))*log 2

lemma log_fee : 3*log (576/23) ≤ 14*log 2 := by
  have h := log_le_log (by norm_num : (0:ℝ) < (576/23)^3)
    (by norm_num : (576/23:ℝ)^3 ≤ 2^14)
  rw [log_pow,log_pow] at h
  norm_num at h
  exact h

variable [Fintype V]

theorem interpolate (p : 0 < G.cliqueNum) (v : k+1 ≤ G.cliqueNum+d)
    (i : k+1 ≤ #S) (a0 : 0 ≤ a)
    (u : (k+a*d)*(#S:ℝ) ≤ 2*(mass G S:ℝ)) :
    28*baseLog k + 3*a*log (diag (k+1)) ≤ (28+3*a)*log (diagonalGraphRamsey G) := by
  have l : (k:ℝ)+1 ≤ #S := by exact_mod_cast i
  have t : 0 < log 2 := log_pos (by norm_num)
  have r := div_le_div_of_nonneg_left t.le (by positivity : 0 < (k:ℝ)+1) l
  have w := dense_log S (show 0 < #S by omega) (G := G) (a := (k+a*d)/2)
    (by linarith only [u])
  have b := mul_le_mul_of_nonneg_left (log_clique p (Nat.succ_pos k) v) a0
  have c := mul_le_mul_of_nonneg_left log_fee
    (by positivity : 0 ≤ a*(d:ℝ))
  unfold baseLog
  rw [sub_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  linarith only [w,r,b,c]

theorem interpolate_clique (p : 0 < G.cliqueNum) (i : k+1 ≤ #S) (a0 : 0 ≤ a)
    (u : (k+a*(k+1-G.cliqueNum:ℝ))*(#S:ℝ) ≤ 2*(mass G S:ℝ))
    (b : G.cliqueNum ≤ k+1) :
    28*baseLog k + 3*a*log (diag (k+1)) ≤ (28+3*a)*log (diagonalGraphRamsey G) := by
  apply interpolate (S := S) (d := k+1-G.cliqueNum) p (by omega) i a0
  rwa [Nat.cast_sub b,Nat.cast_add,Nat.cast_one]

#print axioms log_fee
#print axioms interpolate
#print axioms interpolate_clique
end Bounds87
