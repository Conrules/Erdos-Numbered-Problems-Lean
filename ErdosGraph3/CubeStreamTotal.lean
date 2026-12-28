import ErdosGraph3.CubeStreamCost

/-!
# Resampling pair costs on the moving classes

Charge only pairs whose two directions lie in the same class.
Summing over the classes and then averaging counts any one
ordered pair at a given word at most once. The mean number
of classes enters linearly in the resulting bound.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V}
  {N R : ℕ} {f : Rules V} {w : V → V → ℝ} {z : ℝ}

open Window

variable {C : Type*} {c : Finset V → V → C} {F : V → V → Finset V → ℝ}

def charge (F : V → V → Finset V → ℝ) (J x : Finset V) (i j : V) :=
  (uniform V).E fun y => F i j (paste J y x)

def bill (F : V → V → Finset V → ℝ) (I : Finset V) :=
  pairs (fun i j => (uniform V).E (F i j)) I

omit [LinearOrder V] in
theorem mean_pairs (I : Finset V) (F : V → V → Finset V → ℝ) :
    (uniform V).E (fun x => pairs (fun i j => F i j x) I) = bill F I := by
  unfold pairs bill
  rw [mean_sum I (fun i x => ∑ j ∈ I, F i j x)]
  exact sum_congr rfl (fun i _ => mean_sum I (F i))

omit [LinearOrder V] [Fintype V] in
theorem across (I : Finset V) (c : Finset V → V → C) (x : Finset V)
    (h : ∀ i j, 0 ≤ w i j) :
    (∑ a ∈ seen I c x, pairs w (part I c a x)) ≤ pairs w I := by
  refine le_trans ?_ (part_sum I c x (fun i => ∑ j ∈ I, w i j)).le
  exact sum_le_sum fun a _ => sum_le_sum fun i _ =>
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => h i j

theorem Partition.charges (p : Partition I c) (h : ∀ i j x, 0 ≤ F i j x) :
    (uniform V).E (fun x => ∑ a ∈ seen I c x,
      pairs (charge F (part I c a x) x) (part I c a x)) ≤ bill F I := by
  have r := p.transfer (fun A z => pairs (fun i j => F i j z) A) (by simp [pairs])
  rw [← mean_pairs]
  refine le_trans (le_of_eq (Eq.trans ?_ r)) ((uniform V).mono fun x =>
    across I c x fun i j => h i j x)
  apply (uniform V).congr
  intro x
  apply sum_congr rfl
  intro a _
  exact (mean_pairs _ (fun i j y => F i j (paste (part I c a x) y x))).symm

def Controls (N R : ℕ) (I : Finset V) (c : Finset V → V → C)
    (f : Rules V) (F : V → V → Finset V → ℝ) :=
  ∀ x a, Bounded N R (part I c a x) (pin (part I c a x) f x)
    (charge F (part I c a x) x)

theorem Controls.total (p : Partition I c) (q : Controls N R I c f F)
    (h : ∀ i j x, 0 ≤ F i j x) (hz : 2 * (R : ℝ) ≤ z) :
    3*z*((N : ℝ)*(∑ i ∈ I, bias f i) - 11 * I.card) ≤
      2*N*z^2 * colors I c + 4*(N : ℝ)*R*bill F I := by
  have r (x : Finset V) : 3*z*((N : ℝ) * (∑ a ∈ seen I c x,
      ∑ i ∈ part I c a x, bias (pin (part I c a x) f x) i) - 11 * I.card) ≤
      2*N*z^2 * (seen I c x).card + 4*(N : ℝ)*R * (∑ a ∈ seen I c x,
        pairs (charge F (part I c a x) x) (part I c a x)) := by
    have v := sum_le_sum (s := seen I c x) (fun a _ => part_cost (q x a)
      (fun i j => (uniform V).nnE fun y => h i j _) hz)
    rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum,part_card,
      sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ (2 * (N:ℝ) * z^2),← mul_sum] at v
    exact v
  have b := (uniform V).mono r
  rw [(uniform V).left,(uniform V).sub,(uniform V).left,p.biases,(uniform V).const,
    (uniform V).add,(uniform V).left,(uniform V).left] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (p.charges h) (by positivity)))

end Stream

#print axioms Stream.Partition.charges
#print axioms Stream.Controls.total
end Bounds86
