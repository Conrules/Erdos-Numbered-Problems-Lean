import ErdosGraph3.RamseyInverseRoot
import ErdosGraph3.SkewUpperSecond

/-!
# A quantitative lower bound for the density Ramsey number

Invert the finite local-lemma inequality directly at the first
failing order. At density zero this gives a diagonal Ramsey bound.
-/

noncomputable section
namespace RamseyGaps.Inverse
open Filter Real
open scoped Topology
open scoped Classical

variable {B D : ℕ → ℕ} {m n k : ℕ} {r c : ℝ}

variable {α β : ℝ}

open Bounds563 Bounds563.Entropy

lemma skew_dual (a : 0 ≤ α) :
    Dual (fun n => F n α) (Bounds563.Inverse.threshold α) :=
  fun m n _ => Bounds563.Inverse.inverse a m n

lemma diagonal : Dual (fun n => F n 0) diag := by
  intro m n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact Bounds563.Inverse.dual_zero n k

theorem log_lower (h : Dual (fun n => F n α) D)
    (a : 0 ≤ α) (b : α < 1/2) (p : 3 ≤ m) :
    (m:ℝ)*(rate α/2) + log m + rate α/2 - 1 -
      (3+3/2*log m)/(m-2) < log (D m) := by
  have v : m < F (D m) α :=
    lt_of_not_ge fun i => (Nat.lt_irrefl _) ((h m _ (by omega)).mp i)
  have r : 0 < D m := by
    have w : F 0 α ≤ m := by
      apply Bounds563.Inverse.exists_iff.mpr
      refine ⟨⊥,fun S i => ?_⟩
      have q := Finset.card_le_univ S
      rw [Fintype.card_fin] at q
      omega
    exact (h m _ (by omega)).mp w
  have g : ¬ Upper.fits (rate α) (log (D m)) m := fun j =>
    v.not_ge (Upper.finite a b.le p r j)
  unfold Upper.fits at g
  have w := lt_of_not_ge g
  have l : (3:ℝ) ≤ m := by exact_mod_cast p
  rw [sub_lt_comm,lt_div_iff₀ (show 0 < (m:ℝ)-2 by linarith)]
  linarith only [w]
#print axioms skew_dual
#print axioms diagonal
#print axioms log_lower
end RamseyGaps.Inverse
