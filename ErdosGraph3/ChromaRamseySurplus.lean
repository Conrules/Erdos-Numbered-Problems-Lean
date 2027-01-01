import ErdosGraph3.ChromaStableLinear
import ErdosGraph3.ChromaRamseyBlend

/-!
# Recovering logarithmic growth from the clique deficit

For a graph with a small non-colourable set, divide the
clique deficit by the constant from the density lemma.
The quotient gives a density gain and the remainder costs
at most one unit of that gain.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

open Stable
variable [Fintype V]

lemma improve (u : ¬ Bounds627.Paint G S k) (v : 64 ≤ m) (w : 4 * #S ≤ m*k)
    (h : G.cliqueNum + factor m * d ≤ k) :
    baseLog k + d*(log 2/2) ≤ log (diagonalGraphRamsey G) := by
  obtain ⟨U,i,g⟩ := critical_subset u
  rcases Nat.eq_zero_or_pos d with e|e
  · rw [e,Nat.cast_zero,zero_mul,add_zero,baseLog,sub_mul,
      div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
    linarith only [core_log g]
  obtain ⟨T,_,c⟩ := (alternative u v w e).resolve_left h.not_gt
  have b : 0 < #T := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,zero_mul] at c
    have y := Separator.local_cap G T
    rw [Separator.links,induced_sum,Nat.eq_zero_of_le_zero l] at y
    unfold mass at c
    omega
  have s : k < #T := by
    have y := Separator.local_cap G T
    rw [Separator.links,induced_sum] at y
    have j : #T * k < #T * #T := by
      unfold mass at c
      linarith only [y,c,Nat.zero_le (#T*d),Nat.zero_le #T]
    exact lt_of_mul_lt_mul_left j (Nat.zero_le _)
  have t : (#T:ℝ)*(k+d) < 2*(mass G T:ℝ) := by exact_mod_cast c
  have j := dense_log (G := G) (a := ((k:ℝ)+d)/2) T b (by linarith only [t])
  have o := div_le_div_of_nonneg_left (log_pos (by norm_num : (1:ℝ) < 2)).le
    (by positivity : (0:ℝ) < k+1)
    (show (k:ℝ)+1 ≤ #T by exact_mod_cast s)
  rw [baseLog,sub_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  linarith only [j,o]

#print axioms improve
end Bounds87
