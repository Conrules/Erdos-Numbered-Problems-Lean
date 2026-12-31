import ErdosGraph3.GapBiasedMass

/-!
# Two costs for reconstructing an extension

An all-red constraint adds no weight. An all-blue
constraint multiplies the weight of its restriction by
w to the power of its size.
-/

noncomputable section
namespace RamseyGaps.Biased
open Finset Real RamseyGaps.Local
open scoped Classical

variable {V : Type} {F H C D : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b c d r s : ℕ} {a w z : ℝ}

def red_fill (F H : Finset (Finset V)) (S B : Finset V) :=
  (valid F H (S \ B)).image (· ∪ B)

def blue_fill (F H : Finset (Finset V)) (S B : Finset V) :=
  valid F H (S \ B)

lemma red_bound (F H : Finset (Finset V)) (a : 0 ≤ w) (h : B ⊆ S) :
    mass w S (red_fill F H S B) ≤ value F H w (S \ B) := by
  unfold red_fill mass
  refine (sum_image_le_of_nonneg (fun _ _ => nn a _ _)).trans ?_
  refine sum_le_sum fun T i => ?_
  have u := (mem_valid.mp i).1
  have d : Disjoint T B := disjoint_left.mpr fun x t => (mem_sdiff.mp (u t)).2
  rw [wt,wt,card_union_of_disjoint d,card_sdiff_of_subset h]
  exact le_of_eq (congrArg (w ^ ·) (by omega))

lemma blue_sum (F H : Finset (Finset V)) (w : ℝ) (h : B ⊆ S) :
    mass w S (blue_fill F H S B) = w^#B * value F H w (S \ B) := by
  rw [value,mass,mass,mul_sum]
  refine sum_congr rfl fun T i => ?_
  have u := card_le_card (mem_valid.mp i).1
  rw [card_sdiff_of_subset h] at u
  have q := card_le_card h
  rw [wt,wt,card_sdiff_of_subset h,←pow_add]
  congr 1
  omega
#print axioms red_bound
#print axioms blue_sum
end RamseyGaps.Biased
