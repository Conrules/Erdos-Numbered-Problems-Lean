import ErdosGraph3.SizeLinear
import Mathlib.Data.Nat.Sqrt

/-!
# A bound for H₅ versus an arbitrary target

With no assumption on degeneracy we get R(H₅,H) ≤ ⌈129 m^(5/4)⌉ for
m ≥ 1. We give the slightly better exact sufficient threshold in fourth powers.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

theorem sqrt_degeneracy (H : SimpleGraph W) [DecidableRel H.Adj] :
    Degenerate H univ (Nat.sqrt (2 * #H.edgeFinset)) := by
  intro T _ ne
  obtain ⟨x,hx,lo⟩ := exists_min_image T (deg H T) ne
  refine ⟨x,hx,Nat.le_sqrt'.mpr ?_⟩
  calc
    _ = deg H T x * deg H T x := sq _
    _ ≤ #T * deg H T x := Nat.mul_le_mul_right _ (deg_lt H hx).le
    _ = ∑ _y ∈ T, deg H T x := by simp
    _ ≤ ∑ y ∈ T, deg H univ y := sum_le_sum fun y hy =>
      (lo y hy).trans (deg_mono H (subset_univ T) y)
    _ ≤ ∑ y, deg H univ y := subcount _
    _ = _ := deg_sum H

lemma fourth_power {m N : ℕ} (h : 2916^2 * (2*m)^5 ≤ N^4) :
    36 * m ≤ N ∧ 2916 * (Nat.sqrt (2*m))^5 ≤ N^2 := by
  constructor
  · have h45 : m^4 ≤ m^5 := by
      rcases m with _ | m
      · decide
      exact Nat.pow_le_pow_right (by omega) (by decide)
    by_contra! bad
    have w : N^4 < (36*m)^4 := Nat.pow_lt_pow_left bad (by decide)
    nlinarith [Nat.zero_le (m^5)]
  · by_contra! bad
    have bad' := Nat.pow_lt_pow_left bad (show 2 ≠ 0 by decide)
    have r : (Nat.sqrt (2*m))^2 ≤ 2*m := Nat.le_sqrt'.mp le_rfl
    have e := Nat.pow_le_pow_left r 5
    nlinarith

theorem erdos_567_h5_general (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (pos : 0 < Fintype.card V) (active : ∀ x, ∃ y, H.Adj x y)
    (size : 2916^2 * (2 * #H.edgeFinset)^5 ≤ (Fintype.card V)^4) :
    H5 ⊑ G ∨ H ⊑ Gᶜ :=
  erdos_567_h5 G H rfl pos active (fourth_power size).1
    (sqrt_degeneracy H) (fourth_power size).2

#print axioms sqrt_degeneracy
#print axioms erdos_567_h5_general
end Bounds567
