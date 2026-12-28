import ErdosGraph3.CubeDynamic
import Mathlib.Algebra.Order.Chebyshev

/-!
# An ordered bound in terms of the mean number of classes

The moving color set can be infinite. Only the mean number of
colors that occur in a word enters the estimate. An individual
square may be omitted whenever its directions have different
colors, as long as every monochromatic face is square-free.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] [Fintype V] {C : Type*} {I : Finset V}
  {c : Finset V → V → C} {f : Rules V} {r : ℝ}

def colors (I : Finset V) (c : Finset V → V → C) :=
  (uniform V).E fun x => ((seen I c x).card : ℝ)

omit [LinearOrder V] in
theorem colors_le [Fintype C] (I : Finset V) (c : Finset V → V → C) :
    colors I c ≤ Fintype.card C :=
  (uniform V).le fun _ => Nat.cast_le.mpr (card_le_univ _)

omit [LinearOrder V] in
theorem mean_root (l : colors I c ≤ r) :
    (uniform V).E (fun x => ∑ a ∈ seen I c x, Real.sqrt (part I c a x).card) ≤
      Real.sqrt (r * I.card) := by
  apply Real.le_sqrt_of_sq_le
  refine ((uniform V).sq _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _))
  unfold colors
  rw [← (uniform V).right]
  apply (uniform V).mono
  intro x
  have t := sq_sum_le_card_mul_sum_sq (s := seen I c x)
    (f := fun a => Real.sqrt (part I c a x).card)
  simpa only [Real.sq_sqrt (Nat.cast_nonneg _),part_card] using t

def Organized (I : Finset V) (c : Finset V → V → C) (f : Rules V) :=
  ∀ x a, SideSymmetric (part I c a x) (pin (part I c a x) f x)

theorem moving_cut (p : Partition I c) (o : Organized I c f)
    (q : ∀ x a, SquareFree (part I c a x) (pin (part I c a x) f x))
    (b : Blind I f) (l : colors I c ≤ r) :
    (∑ i ∈ I, bias f i) ≤ 2 * Real.sqrt (r * I.card) + 6 * r := by
  rw [← p.biases]
  have w (x : Finset V) :
      (∑ a ∈ seen I c x, ∑ i ∈ part I c a x, bias (pin (part I c a x) f x) i) ≤
      2 * (∑ a ∈ seen I c x, Real.sqrt (part I c a x).card) + 6 * (seen I c x).card := by
    refine (sum_le_sum (fun a _ => cut_sum (o x a) (q x a)
      (b.pin (filter_subset _ _) x))).trans_eq ?_
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm _ (6:ℝ)]
  refine ((uniform V).mono w).trans ?_
  rw [(uniform V).add,(uniform V).left,(uniform V).left]
  exact add_le_add (mul_le_mul_of_nonneg_left (mean_root l) (by norm_num))
    (mul_le_mul_of_nonneg_left l (by norm_num))

theorem moving_bound (p : Partition I c) (o : Organized I c f)
    (q : SquareFree I f) (b : Blind I f) (l : colors I c ≤ r) :
    (∑ i ∈ I, bias f i) ≤ 2 * Real.sqrt (r * I.card) + 6 * r :=
  moving_cut p o (fun x _ => q.pin (filter_subset _ _) x) b l

end Stream

#print axioms Stream.mean_root
#print axioms Stream.moving_cut
#print axioms Stream.moving_bound
end Bounds86
