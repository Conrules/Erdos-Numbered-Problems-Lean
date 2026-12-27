import ErdosGraph3.CubeMean
import Mathlib.Tactic.Ring

/-!
# Fluctuation of two disjoint coordinate sums

The difference between the total spins of two sides has second
moment equal to the sum of their cardinalities. This controls the
loss from choosing a side according to the lower endpoint of an
edge rather than independently at each vertex.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V]

def spin (i : V) (x : Finset V) : ℝ := if i ∈ x then 1 else -1

def totalSpin (B x : Finset V) : ℝ := ∑ i ∈ B, spin i x

theorem spin_toggle (i : V) (x : Finset V) : spin i (toggle i x) = -spin i x := by
  by_cases h : i ∈ x <;> simp [spin,toggle,h]

theorem spin_other {i j : V} (h : j ≠ i) (x : Finset V) :
    spin j (toggle i x) = spin j x := by simp [spin,toggle_other h]

variable [Fintype V]

theorem orthogonal (i j : V) :
    (uniform V).E (fun x => spin i x * spin j x) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,← (uniform V).const 1]
    apply (uniform V).congr
    intro x
    by_cases hi : i ∈ x <;> simp [spin,hi]
  · rw [if_neg h]
    have t := mean_toggle i (fun x => spin i x * spin j x)
    have e (x : Finset V) : spin i (toggle i x) * spin j (toggle i x) =
        (-1) * (spin i x * spin j x) := by
      rw [spin_toggle,spin_other (Ne.symm h)]
      ring
    simp only [e,(uniform V).left] at t
    linarith

theorem spin_cross (B : Finset V) (i : V) :
    (uniform V).E (fun x => spin i x * totalSpin B x) = if i ∈ B then 1 else 0 := by
  simp only [totalSpin,mul_sum]
  rw [mean_sum B (fun j x => spin i x * spin j x)]
  simp [orthogonal]

theorem spin_inter (B C : Finset V) :
    (uniform V).E (fun x => totalSpin B x * totalSpin C x) = ((B ∩ C).card : ℝ) := by
  simp only [show ∀ x, totalSpin B x = ∑ i ∈ B, spin i x from fun _ => rfl,sum_mul]
  rw [mean_sum B (fun i x => spin i x * totalSpin C x)]
  simp only [spin_cross,← sum_filter]
  have h : B.filter (· ∈ C) = B ∩ C := by ext; simp
  simp [h]

def variation (L R x : Finset V) : ℝ := |totalSpin L x - totalSpin R x|

theorem variation_sq {L R : Finset V} (hd : Disjoint L R) :
    (uniform V).E (variation L R) ^ 2 ≤ L.card + (R.card : ℝ) := by
  refine ((uniform V).sq _).trans_eq ?_
  have eq (x : Finset V) :
      variation L R x ^ 2 = totalSpin L x * totalSpin L x + totalSpin R x * totalSpin R x -
        2 * (totalSpin L x * totalSpin R x) := by
    rw [variation,sq_abs]
    ring
  simp only [eq,(uniform V).sub,(uniform V).add,(uniform V).left,spin_inter]
  simp [disjoint_iff_inter_eq_empty.mp hd]

theorem variation_bound {L R : Finset V} (hd : Disjoint L R) {n : ℕ}
    (hl : L.card = n^2) (hr : R.card = n^2) :
    (uniform V).E (variation L R) ≤ 2 * (n : ℝ) := by
  have b := variation_sq hd
  rw [hl,hr,Nat.cast_pow] at b
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

#print axioms orthogonal
#print axioms variation_sq
#print axioms variation_bound
end Bounds86
