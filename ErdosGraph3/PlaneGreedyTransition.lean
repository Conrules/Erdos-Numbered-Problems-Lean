import ErdosGraph3.PlaneGreedyMove

/-!
# One step of the weighted covering argument

An uncovered block is worth a factor 1+αn more at the
next step. Simultaneously roll back one Bernoulli step
in the block weights. Only saturation on other blocks
can obstruct the cancellation.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T Q : Finset P} {a : P}
  {n k m H : ℕ} {α β x y z u v : ℝ} {f g : ℕ → ℝ}

variable [Fintype L]

def advance (β : ℝ) (f : ℕ → ℝ) (s : ℕ) := f s + β*diff f s

lemma priced (A : L → Finset P) (S : Finset P) (β : ℝ) (f : ℕ → ℝ) :
    potential A (advance β f) S = potential A f S + β*potential A (diff f) S := by
  simp only [potential,advance,sum_add_distrib,mul_sum]

variable [Fintype P]

lemma transition (h : Family A n) (s : valid A H S) (p : 0 < H)
    (l : ((saturated A H S).card:ℝ) ≤ n)
    (a : 0 ≤ α) (b : α*Fintype.card P ≤ 1) (v : 0 ≤ u) (o : Monotone f) :
    ∃ T : Finset P, valid A H T ∧ score A f ((1+α*n)*u) T ≤
      score A (advance (α*n) f) u S +
        α*((saturated A H S).card:ℝ)*(u*holes A S) := by
  have m : 0 ≤ (1+α*n)*u := by positivity
  obtain ⟨T,e,w⟩ := move_le s α a b (score A f ((1+α*n)*u))
  refine ⟨T,e,w.trans ?_⟩
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (change h p o m S) a)).trans ?_
  unfold score
  rw [priced]
  have g := mul_nonneg v (holes_nn A S)
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg α) (show 0 ≤ (n:ℝ) by positivity))
    (mul_nonneg (sub_nonneg.mpr l) g)]
#print axioms priced
#print axioms transition
end Bounds1159.Greedy
