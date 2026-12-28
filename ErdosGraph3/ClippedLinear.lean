import ErdosGraph3.ClippedH5

/-!
# A linear Ramsey bound with no cutoff

For d⁵ ≤ m² (log m)³ we give an explicit linear coefficient. A scale
parameter states exactly how to trade constants between the degree and
order hypotheses. All logarithms are natural.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset V} {N D d : ℕ} {r : ℝ}

theorem erdos_567_h5_coefficient (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] {m c : ℕ} (count : #H.edgeFinset = m) (mp : 0 < m)
    (active : ∀ x, ∃ y, H.Adj x y) (low : Degenerate H univ d)
    (hc : 36 ≤ c) (order : c*m ≤ Fintype.card V)
    (lim : 2097152^3*(d:ℝ)^5 ≤ (c:ℝ)^2*(m:ℝ)^2*(log m)^3) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  have e := (Nat.mul_le_mul_right _ hc).trans order
  apply erdos_567_h5_entropy G H rfl (by omega) active (by omega) low
  have a : (1:ℝ) ≤ m := by exact_mod_cast mp
  have u : (m:ℝ) ≤ Fintype.card V := by exact_mod_cast (show m ≤ Fintype.card V by omega)
  have x : (c:ℝ)*m ≤ Fintype.card V := by exact_mod_cast order
  have s := pow_le_pow_left₀ (by positivity) x 2
  rw [mul_pow] at s
  exact lim.trans (mul_le_mul s
    (pow_le_pow_left₀ (log_nonneg a) (log_le_log (one_pos.trans_le a) u) 3)
    (pow_nonneg (log_nonneg a) 3) (sq_nonneg _))

theorem erdos_567_h5_three_fifths (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] {m : ℕ} (count : #H.edgeFinset = m) (mp : 0 < m)
    (active : ∀ x, ∃ y, H.Adj x y) (low : Degenerate H univ d)
    (lim : (d:ℝ)^5 ≤ (m:ℝ)^2*(log m)^3)
    (order : 3037000500*m ≤ Fintype.card V) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  apply erdos_567_h5_coefficient G H count mp active low (by decide : 36 ≤ 3037000500) order
  have a := pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 5
  norm_num
  linarith only [a,lim]

#print axioms erdos_567_h5_coefficient
#print axioms erdos_567_h5_three_fifths
end Bounds567.Packing.Clipped
