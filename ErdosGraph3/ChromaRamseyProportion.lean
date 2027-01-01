import ErdosGraph3.ChromaRamseyShort

/-!
# Erdős 87. Allowing a positive fraction of extra vertices

For every epsilon in the first question there is a positive
fraction 1/r of k up to which any of the size, clique and
edge conditions in Short suffices. The conclusion is uniform
in k and the finite graph.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

lemma amortize (p : 0 ≤ a) (q : a < 1) (u : a^r < 23/576) (t : 0 < r) (s : r ≤ k) :
    a^k < (23/576:ℝ)^(k/r) := by
  have i : k/r ≠ 0 := (Nat.div_pos s t).ne'
  calc
    a^k ≤ a^(r*(k/r)) := pow_le_pow_of_le_one p q.le (Nat.mul_div_le _ _)
    _ = (a^r)^(k/r) := pow_mul _ _ _
    _ < _ := pow_lt_pow_left₀ u (pow_nonneg p _) i

theorem erdos_87_proportional (p : 0 < ε) (q : ε < 1) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ k : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.chromaticNumber = (k : ℕ∞) → Short G k (k/r) →
      (diagonalGraphRamsey G:ℝ) > (1-ε)^k * diag k := by
  have u : 1-ε < 1 := by linarith
  have z : 0 ≤ 1-ε := by linarith
  obtain ⟨r,h⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 23/576 by norm_num) u
  have t : 0 < r := Nat.pos_of_ne_zero (fun e => by rw [e] at h;norm_num at h)
  refine ⟨r,t,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop r] with k a b V _ G w g
  have l : 0 < (diag k:ℝ) :=
    Nat.cast_pos.mpr ((show 0 < k by omega).trans_le (Spencer.trivial_size (by omega)))
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (amortize z u h t b) l)
    (finite_short g a w)

#print axioms amortize
#print axioms erdos_87_proportional
end Bounds87
