import ErdosGraph3.ChromaRamseyLog

/-!
# Erdős 87. The first moment and a density test

The uniform estimate uses a critical set as in the working report
at https://www.erdosproblemaday.com/report/87 . The second
test permits any dense vertex set and compares directly
with the diagonal Ramsey number rather than using an
upper estimate for it.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V]

lemma dense_log (S : Finset V) (h : 0 < #S) (u : (#S:ℝ)*a ≤ mass G S) :
    a*log 2 - log 2 / #S ≤ log (diagonalGraphRamsey G) := by
  have p : 0 < (#S:ℝ) := by exact_mod_cast h
  have t := (mul_le_mul_of_nonneg_right u (log_pos (by norm_num : (1:ℝ) < 2)).le).trans
    (log_set h G)
  apply le_of_mul_le_mul_left _ p
  rw [mul_sub,mul_div_cancel₀ _ p.ne']
  linarith only [t]

lemma core_log (h : Critical G S k) :
    k/2 * log 2 - log 2 / (k+1) ≤ log (diagonalGraphRamsey G) := by
  have t : (#S:ℝ) * k ≤ 2 * (mass G S:ℝ) := by exact_mod_cast h.core_edges
  have i : (k:ℝ)+1 ≤ #S := by exact_mod_cast h.long
  have p := div_le_div_of_nonneg_left (log_pos (by norm_num : (1:ℝ) < 2)).le
    (by positivity : 0 < (k:ℝ)+1) i
  exact (sub_le_sub_left p _).trans
    (dense_log S (Nat.zero_lt_of_lt h.long) (by linarith only [t]))

theorem uniform (h : G.chromaticNumber = (k : ℕ∞)) (p : 0 < k) :
    (2:ℝ)^(((k:ℝ)-1)/2 - 1/k) ≤ diagonalGraphRamsey G := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨S,g⟩ := critical h
  have t : k.succ ≤ Fintype.card V := g.long.trans_le (card_le_univ S)
  have a : 0 < (diagonalGraphRamsey G:ℝ) :=
    Nat.cast_pos.mpr (p.trans_le (t.trans (order G)))
  apply (log_le_log_iff (by positivity) a).mp
  rw [log_rpow (by norm_num),Nat.cast_succ,sub_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  linarith only [core_log g]

theorem beats (h : 0 < #S)
    (t : (#S:ℝ)*log (diag k) + log 2 < (mass G S:ℝ)*log 2) :
    diag k < diagonalGraphRamsey G := by
  by_contra! g
  have u : 0 < (diagonalGraphRamsey G:ℝ) :=
    Nat.cast_pos.mpr (h.trans_le ((card_le_univ _).trans (order G)))
  have l := log_le_log u (Nat.cast_le.mpr g)
  have w := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (#S))
  linarith only [w,t,log_set h G]

#print axioms dense_log
#print axioms core_log
#print axioms uniform
#print axioms beats
end Bounds87
