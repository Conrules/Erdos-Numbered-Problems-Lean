import ErdosGraph3.CubeSweepEnergy

/-!
# Total error along a nested sequence of prefixes

The loss from averaging one more bit has a square-summable
bound independent of the dimension. The statistic can depend
on the entire word while the growing set tracks the cut.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {V : Type*} [LinearOrder V] {B C I : Finset V}
  {W : Finset V → Finset V → ℝ}

theorem path (F : Finset V → ℝ) (g : Finset V → V → ℝ)
    (h : ∀ B : Finset V, ∀ i ∉ B, g B i ≤ F (insert i B) - F B) (I : Finset V) :
    (∑ i ∈ I, g (pre I i) i) ≤ F I - F ∅ := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert a I w ih =>
    have na : a ∉ I := fun ha => (w a ha).false
    have e : pre (insert a I) a = I := by
      ext j
      simp only [mem_pre,mem_insert]
      grind
    have b (i : V) (hi : i ∈ I) : g (pre (insert a I) i) i = g (pre I i) i := by
      have t := w i hi
      congr 1
      ext j
      simp only [mem_pre,mem_insert]
      grind
    rw [sum_insert na,e,sum_congr rfl b]
    linarith only [h I a na,ih]

structure Rising (W : Finset V → Finset V → ℝ) : Prop where
  unit : ∀ B, UnitRange (W B)
  grows : ∀ B : Finset V, ∀ i ∉ B, ∀ x, W B x ≤ W (insert i B) x

variable [Fintype V]

def avg (W : Finset V → Finset V → ℝ) (B : Finset V) := orbitMean B (W B)

def step (W : Finset V → Finset V → ℝ) (B : Finset V) (i : V) :=
  distance (avg W B) (orbitMean (insert i B) (W B))

theorem Rising.step_sq (h : Rising W) (I : Finset V) :
    (∑ i ∈ I, step W (pre I i) i ^ 2) ≤ 1 := by
  have e := path (fun B => value (avg W B)) (fun B i => step W B i ^ 2)
    (fun B i ni => change_step (subset_insert i B) (h.grows B i ni) (h.unit _)) I
  exact e.trans ((sub_le_self _ ((h.unit _).project _).value_nn).trans (value_le _))

theorem Rising.total (h : Rising W) (I : Finset V) :
    (∑ i ∈ I, step W (pre I i) i) ≤ Real.sqrt I.card := by
  apply Real.le_sqrt_of_sq_le
  exact (sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => step W (pre I i) i)).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (h.step_sq I))

end Sweep

#print axioms Sweep.path
#print axioms Sweep.Rising.step_sq
#print axioms Sweep.Rising.total
end Bounds86
