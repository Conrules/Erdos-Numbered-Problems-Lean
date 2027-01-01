import ErdosGraph3.ChromaRamseyBlend
import ErdosGraph3.ChromaTutteCritical

/-!
# Erdős 87. Interpolation below twice the chromatic number

For a (k+1)-chromatic graph with a critical core of
order n, any nonnegative a with (1+a)n ≤ 2k works.
Thus a fixed positive gain in the logarithmic bound holds
on every range n ≤ (2−δ)k, with δ fixed in (0,1).
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V]

omit [Fintype V] in
lemma Critical.density (h : Critical G S k) (w : #S = k+1+t)
    (p : (1+a)*(#S:ℝ) ≤ 2*k) :
    (k+a*t)*(#S:ℝ) ≤ 2*(mass G S:ℝ) := by
  have b : (#S:ℝ)*(k+t) ≤ 2*(mass G S:ℝ) + 2*t*(t+1) := by
    exact_mod_cast Separator.near_complete h w
  have q : (#S:ℝ) = k+1+t := by exact_mod_cast w
  have v : 2*((t:ℝ)+1) + a*#S ≤ #S := by linarith only [p,q]
  linarith only [b,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) t)]

theorem core_gain (w : G.chromaticNumber = ((k+1:ℕ):ℕ∞))
    (h : Critical G S k) (l : 0 ≤ a) (p : (1+a)*(#S:ℝ) ≤ 2*k) :
    28*baseLog k + 3*a*log (diag (k+1)) ≤ (28+3*a)*log (diagonalGraphRamsey G) := by
  obtain ⟨t,b⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ #S from h.long)
  have v := deficit h.1
  exact interpolate (nonempty_clique w (Nat.succ_pos _))
    (show k+1 ≤ G.cliqueNum + t by omega) h.long l (h.density b p)

theorem order_gain (w : G.chromaticNumber = ((k+1:ℕ):ℕ∞))
    (l : 0 ≤ a) (p : (1+a)*(Fintype.card V:ℝ) ≤ 2*k) :
    28*baseLog k + 3*a*log (diag (k+1)) ≤ (28+3*a)*log (diagonalGraphRamsey G) := by
  obtain ⟨S,g⟩ := critical w
  exact core_gain w g l ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_univ S)) (by positivity : 0 ≤ 1+a)).trans p)

#print axioms Critical.density
#print axioms core_gain
#print axioms order_gain
end Bounds87
