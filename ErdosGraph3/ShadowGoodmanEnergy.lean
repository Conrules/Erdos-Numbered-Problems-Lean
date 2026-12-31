import ErdosGraph3.ShadowGoodmanVariance

/-!
# A single row suffices for all pairs on average

Interchanging the order of summation lets us select one
vertex controlling the error over all ordered pairs.
-/

noncomputable section
namespace Bounds1178.Goodman
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z i : V}
  {L s : ℝ} {A B : Finset V} {g : V → V → ℝ} {k : ℕ}

def energy (G : SimpleGraph V) (k : ℕ) (g : V → V → ℝ) :=
  ∑ y, ∑ z, (err G k g y z)^2

lemma average (G : SimpleGraph V) (k : ℕ) (g : V → V → ℝ) :
    ∑ i, energy G (k+1) (step G g i) ≤ ∑ _ : V, (energy G k g + (size V)^4) := by
  have h : energy G k g + (size V)^4 =
      ∑ y, ∑ z, ((err G k g y z)^2 + (size V)^2) := by
    simp only [energy,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,size]
    ring
  simp only [h]
  unfold energy
  rw [cycle_sum,cycle_sum (fun (_ : V) y z => (err G k g y z)^2 + (size V)^2)]
  exact sum_le_sum fun y _ => sum_le_sum fun z _ => row_variance G k g y z

lemma select_row [Nonempty V] (p : energy G k g ≤ k * (size V)^4) :
    ∃ i, energy G (k+1) (step G g i) ≤ ((k+1:ℕ):ℝ) * (size V)^4 := by
  obtain ⟨i,_,a⟩ := exists_le_of_sum_le univ_nonempty (average G k g)
  exact ⟨i,a.trans (by push_cast; linarith only [p])⟩

#print axioms average
#print axioms select_row
end Bounds1178.Goodman
