import ErdosGraph3.PlaneGreedyBudget

/-!
# Starting from the empty set

A small initial block weight suffices. Iterate the score
bound until the coefficient on uncovered blocks is large
enough to invoke the repair lemma under the same cap.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T Q : Finset P} {a : P}
  {n k m H : ℕ} {α β x y z u v : ℝ} {f g : ℕ → ℝ}

variable {F : ℕ → ℕ → ℝ}

variable [Fintype P] [Fintype L]

theorem within.complete (b : within A S F n k (α*n) u) (h : Family A n)
    (w : Forecast H (α*n) F) (s : valid A H S) (a : 0 ≤ α)
    (m : α*Fintype.card P ≤ 1) (v : 0 ≤ u) (t : 36 ≤ (1+α*n)^k*u) :
    ∃ T : Finset P, Meets A T H := by
  induction k generalizing S u with
  | zero =>
    rw [pow_zero,one_mul] at t
    have r := b.bound (by positivity)
    have l := mul_le_mul_of_nonneg_right t (holes_nn A S)
    unfold score at r
    have j : affordable A (F 0) n S := by
      unfold affordable
      linarith only [r,l,potential_nn (w.nn 0) A S,
        mul_nonneg v (holes_nn A S),holes_nn A S]
    obtain ⟨T,_,e⟩ := w.terminal.finish h j s
    exact ⟨T,e⟩
  | succ k ih =>
    obtain ⟨T,e,g⟩ := b.move h w s a m v
    rw [pow_succ,mul_assoc] at t
    exact ih g e (by positivity) t

theorem start (h : Family A n) (w : Forecast H (α*n) F)
    (a : 0 ≤ α) (m : α*Fintype.card P ≤ 1)
    (l : 16*(n:ℝ)*F k 0 ≤ 1) (t : 36*(n:ℝ) ≤ (1+α*n)^k) :
    ∃ T : Finset P, Meets A T H := by
  have p : 0 < (n:ℝ) := by exact_mod_cast h.pos
  have v : ((Fintype.card L):ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast h.count
  have g : score A (F k) (1/n) ∅ ≤ 2*n := by
    have c : 16*(n:ℝ)^2*F k 0 ≤ n := by
      linarith only [mul_le_mul_of_nonneg_left l p.le]
    have r := mul_le_mul_of_nonneg_right v (w.nn k 0)
    have o := (div_le_iff₀ p).mpr (show (↑(Fintype.card L):ℝ) ≤ n*n by rwa [←sq])
    rw [score,potential,holes]
    simp only [hits,inter_empty,card_empty,sum_const,card_univ,nsmul_eq_mul,
      missed,filter_true]
    rw [one_div,inv_mul_eq_div]
    linarith
  have z : within A ∅ F n k (α*n) (1/n) :=
    le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g) (by positivity)) p.le
  refine z.complete h w (by simp [valid,hits]) a m (by positivity) ?_
  rw [← mul_div_assoc,mul_one]
  exact (le_div_iff₀ p).mpr t
#print axioms within.complete
#print axioms start
end Bounds1159.Greedy
