import ErdosGraph3.RadoPairLaw

/-!
# Pointwise cost and first moment for the pair comparison

The common available set enters with a minus sign. A lower
partition-function bound on that set therefore yields a saving.
We use the same scale r = t/(1+u) to price its size, the expected
size of a single available set and the size of the entire side.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical
variable {V : Type} {G : V → V → Prop} {A B : Finset V} {D t v u r : ℝ}

def firstCost (G : V → V → Prop) (t v : ℝ) (B I : Finset V) :=
  log v * (#I : ℝ) + t * #(allowed G I B)

def widthSum (G : V → V → Prop) (t : ℝ) (A B : Finset V) :=
  ∑ I ∈ family G A, part G t B I * (#(allowed G I B) : ℝ)

theorem part_pos (G : V → V → Prop) (B I : Finset V) (ht : 0 < t) :
    0 < part G t B I := mul_pos (pow_pos ht _) (Z_pos G _ ht)

theorem log_part (G : V → V → Prop) (B I : Finset V) (ht : 0 < t) (hv : 0 < v) :
    log (part G t B I) - log ((t/v)^#I) ≤ firstCost G t v B I := by
  rw [part, log_mul (pow_pos ht _).ne' (Z_pos G _ ht).ne', log_pow, log_pow,
    log_div ht.ne' hv.ne', firstCost]
  linarith only [Z_upper G (allowed G I B) ht]

theorem Sparse.scale (b : Sparse G B D) (hd : 0 ≤ D) (ht : 0 < t)
    (hu : (1+D)*t = u) (hr : r*(1+u) = t) :
    r * #B ≤ log (Z G B t) := by
  have up : 0 < u := hu ▸ (show 0 < (1+D)*t by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 1+u by positivity)
  have d := b.lower hd ht
  rw [hu] at d
  linarith only [d,congrArg (fun x => x*(#B : ℝ)) hr]

theorem log_twice (b : Sparse G B D) (I J : Finset V)
    (hd : 0 ≤ D) (ht : 0 < t) (hv : 0 < v) (hu : (1+D)*t = u) (hr : r*(1+u) = t) :
    log (part G t B I * part G t B J) - log (twice G t v B (I,J)) ≤
      firstCost G t v B I + firstCost G t v B J -
        r * #(allowed G I B ∩ allowed G J B) := by
  have sub : allowed G I B ∩ allowed G J B ⊆ B := inter_subset_left.trans (allowed_sub ..)
  have p := div_pos ht hv
  unfold twice
  dsimp only
  rw [log_mul (part_pos G B I ht).ne' (part_pos G B J ht).ne',
    log_mul (by positivity) (Z_pos G _ ht).ne',
    log_mul (pow_pos p _).ne' (pow_pos p _).ne']
  linarith only [log_part G B I ht hv, log_part G B J ht hv,
    (b.sub sub).scale hd ht hu hr]

theorem width_cost (G : V → V → Prop) (d : Disjoint A B) (t v : ℝ) :
    ∑ I ∈ family G A, part G t B I * firstCost G t v B I =
      log v * mass G (A ∪ B) A t + t * widthSum G t A B := by
  rw [part_A G d, widthSum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  unfold firstCost
  ring

theorem width_moment (b : Sparse G B D) (d : Disjoint A B) (hd : 0 ≤ D)
    (ht : 0 < t) (hu : (1+D)*t = u) (hr : r*(1+u) = t) :
    r * widthSum G t A B ≤ mass G (A ∪ B) B t := by
  have up : 0 < u := hu ▸ (show 0 < (1+D)*t by positivity)
  rw [widthSum, mul_sum, part_B G d]
  refine sum_le_sum fun I _ => ?_
  have e := (b.sub (allowed_sub G I B)).moment ht
  rw [hu] at e
  apply le_of_mul_le_mul_left _ (show 0 < 1+u by positivity)
  rw [← mul_assoc (1+u) r, mul_comm (1+u) r, hr, part]
  linarith only [mul_le_mul_of_nonneg_left e (pow_nonneg ht.le #I)]

#print axioms log_twice
#print axioms width_moment
end Bounds112.HardCore
