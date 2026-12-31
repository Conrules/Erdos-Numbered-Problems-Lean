import ErdosGraph3.PlaneGreedyLocal

/-!
# Repair without increasing the cap

Charge three units to each uncovered block. If the sum
of the charges and the potential is at most 7n/16, the
averaging argument on any missed block keeps the same
bound after covering it.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T Q : Finset P} {a : P}
  {n k m H : ℕ} {α β x y z u v : ℝ} {f g : ℕ → ℝ}

variable [Fintype L]

structure Terminal (H : ℕ) (f : ℕ → ℝ) : Prop where
  pos : 0 < H
  nn : ∀ s, 0 ≤ f s
  mono : Monotone f
  low : f 0 ≤ 1/16
  high : ∀ s, H ≤ s → 1 ≤ f s
  growth : ∀ s, f (s+1) ≤ 4*f s

def affordable (A : L → Finset P) (f : ℕ → ℝ) (n : ℕ) (S : Finset P) :=
  potential A f S + 3*holes A S ≤ 7*n/16

variable [Fintype P]

lemma Terminal.pick (w : Terminal H f) (h : Family A n)
    (v : affordable A f n S) (e : i ∈ missed A S) :
    ∃ a ∈ A i ∩ openSet A H S, affordable A f n (insert a S) := by
  let Q := A i ∩ openSet A H S
  have g := (mem_filter.mp e).2
  have z := available h (i := i) (S := S) (H := H) (by rw [g];exact w.pos)
  have c := count_sat w.nn w.high A S
  have b : (n:ℝ) ≤ (Q.card:ℝ)+(saturated A H S).card := by exact_mod_cast z
  have y : 0 < (n:ℝ) := by exact_mod_cast h.pos
  unfold affordable at v
  have u := holes_nn A S
  have t : 0 < (Q.card:ℝ) := by linarith
  have m := local_change h w.nn w.mono w.growth g (show Q ⊆ A i from inter_subset_left)
  have r : ∑ p ∈ Q, (potential A f (insert p S) - potential A f S) ≤ ∑ _ ∈ Q, (3:ℝ) := by
    rw [sum_const,nsmul_eq_mul]
    refine m.trans ?_
    linarith [mul_le_mul_of_nonneg_left w.low y.le]
  obtain ⟨a,j,l⟩ := exists_le_of_sum_le (card_pos.mp (by exact_mod_cast t)) r
  refine ⟨a,j,?_⟩
  unfold affordable
  have d := cover_one e (mem_inter.mp j).1
  linarith only [v,l,d]
#print axioms Terminal.pick
end Bounds1159.Greedy
