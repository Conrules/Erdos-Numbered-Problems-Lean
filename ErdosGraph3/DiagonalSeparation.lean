import ErdosGraph3.DiagonalExact

/-!
# Every nonisomorphic competitor is more expensive by an unbounded factor

The estimate is uniform over the other thirteen-edge patterns.
Even the Turán number of the minimizer plus one, multiplied
by a positive integer a, is beaten at every n ≥ (4a)^15.
-/

noncomputable section
namespace Bounds766.Diagonal
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open Bounds766.Growth Bounds766.Sampling
open scoped Classical

open Join Filter
variable {n a : ℕ} {H : SimpleGraph (Fin 8)}

lemma competitor (s : H.edgeSet.ncard = 13) (f : IsEmpty (H ≃g cone 2 0))
    (h : 3000000 ≤ n) : n^5 ≤ 60*(extremalNumber n H)^3 := by
  apply triple_cost _ h
  rintro ⟨b,g⟩
  obtain ⟨i⟩ := classify s b g
  exact f.false i

theorem erdos_766_separation (s : H.edgeSet.ncard = 13)
    (f : IsEmpty (H ≃g cone 2 0)) (p : 0 < a) (u : (4*a)^15 ≤ n) :
    a * (extremalNumber n (cone 2 0) + 1) < extremalNumber n H := by
  have hn : 1073741824 ≤ n :=
    (Nat.pow_le_pow_left (show 4 ≤ 4*a by omega) 15).trans u
  have v : fixed n 8 13 = extremalNumber n (cone 2 0) := by
    rw [fixed,erdos_766_eight_thirteen hn,ENat.toNat_natCast]
  let x := (n:ℝ)^((↑(15:ℕ):ℝ)⁻¹)
  have z : x^15 = n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide)
  have e : 4*(a:ℝ) ≤ x := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by unfold x; positivity)
      (by decide : 15 ≠ 0)).mp
    rw [z]
    exact_mod_cast u
  have hx : 4 ≤ x := (show 4 ≤ 4*(a:ℝ) by exact_mod_cast (show 4 ≤ 4*a by omega)).trans e
  have q := upper_thirteen hx z
  rw [v] at q
  have w : (a:ℝ)*((extremalNumber n (cone 2 0):ℝ)+1) ≤ 51/200*x^25 := by
    linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_right e (show 0 ≤ x^24 by positivity)]
  have l : 51/200*x^25 < (extremalNumber n H:ℝ) := by
    have d : (n:ℝ)^5 ≤ 60*(extremalNumber n H:ℝ)^3 := by
      exact_mod_cast competitor s f (by omega : 3000000 ≤ n)
    rw [← z] at d
    by_contra! c
    linarith only [d,pow_le_pow_left₀ (by positivity) c 3,pow_pos (by linarith : 0 < x) 75]
  exact_mod_cast w.trans_lt l

theorem isolated (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin 8),
      H.edgeSet.ncard = 13 → extremalNumber n H ≤ a*(fixed n 8 13 + 1) →
        Nonempty (H ≃g cone 2 0) := by
  filter_upwards [eventually_ge_atTop ((4*(a+1))^15),eventually_ge_atTop 1073741824]
    with n u hn
  intro H e h
  rw [fixed,erdos_766_eight_thirteen hn,ENat.toNat_natCast] at h
  by_contra! f
  exact (erdos_766_separation e f (Nat.succ_pos _) u).not_ge
    (h.trans (Nat.mul_le_mul_right _ (Nat.le_succ a)))

#print axioms competitor
#print axioms erdos_766_separation
#print axioms isolated
end Bounds766.Diagonal
