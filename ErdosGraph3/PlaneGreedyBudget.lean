import ErdosGraph3.PlaneGreedyForecast

/-!
# A preserved bound for the score

Multiplying the change by the saturation weight turns
the obstruction term into a product of two controlled
quantities. A geometric error allowance pays for it.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T Q : Finset P} {a : P}
  {n k m H : ℕ} {α β x y z u v : ℝ} {f g : ℕ → ℝ}

variable {F : ℕ → ℕ → ℝ}

lemma budgets {X Y R B N : ℝ} (h : (X-2*N)*(1+α*N)^(k+1) ≤ N)
    (a : 0 ≤ α) (p : 0 ≤ N) (r : 0 ≤ R) (u : B ≤ 3*N)
    (g : 16*R*(1+α*N)^(k+1) ≤ 3*N)
    (v : Y ≤ X+α*R*B) : (Y-2*N)*(1+α*N)^k ≤ N := by
  let z := (1+α*N)^(k+1)
  have q : 0 ≤ z := by unfold z;positivity
  have l : R*z*B ≤ N*N := by
    have t := mul_le_mul_of_nonneg_left u (mul_nonneg r q)
    have c := mul_le_mul_of_nonneg_right g p
    unfold z at t ⊢
    linarith only [t,c,mul_nonneg p p]
  have f := mul_le_mul_of_nonneg_right v q
  have j := mul_le_mul_of_nonneg_left l a
  unfold z at f j
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+α*N)
  rw [mul_assoc,←pow_succ]
  linarith only [f,h,j]

lemma count_bound {N R : ℝ} (a : 0 ≤ β) (r : 0 ≤ R)
    (b : 16*R*(1+β)^k ≤ 3*N) : R ≤ N := by
  have y : 1 ≤ (1+β)^k := one_le_pow₀ (by linarith)
  linarith [mul_le_mul_of_nonneg_left y r]

variable [Fintype P] [Fintype L]

theorem within.move (b : within A S F n (k+1) (α*n) u)
    (h : Family A n) (w : Forecast H (α*n) F) (s : valid A H S)
    (a : 0 ≤ α) (m : α*Fintype.card P ≤ 1) (v : 0 ≤ u) :
    ∃ T : Finset P, valid A H T ∧ within A T F n k (α*n) ((1+α*n)*u) := by
  obtain ⟨c,l⟩ := b.parts (by positivity) w v
  have r := count_bound (by positivity) (by positivity) l
  obtain ⟨T,e,g⟩ := transition h s w.terminal.pos r a m v (w.mono k)
  rw [← w.next_eq] at g
  exact ⟨T,e,budgets b a (by positivity) (by positivity) c l g⟩
#print axioms budgets
#print axioms within.move
end Bounds1159.Greedy
