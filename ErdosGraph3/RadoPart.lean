import ErdosGraph3.RadoDelete

/-!
# Comparing one marginal with a lower activity

For an arbitrary split into A and B, condition on the independent
subset chosen in A. The resulting weight has a partition function
factor on a subset of B. A bound on the internal degree of B then
controls this factor in terms of the weighted B-count.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical
variable {V : Type} {G : V → V → Prop} {A B : Finset V} {D t s : ℝ}

def part (G : V → V → Prop) (t : ℝ) (B I : Finset V) :=
  t^#I * Z G (allowed G I B) t

theorem part_Z (G : V → V → Prop) (d : Disjoint A B) (t : ℝ) :
    Z G (A ∪ B) t = ∑ I ∈ family G A, part G t B I := by
  rw [Z,split_sum G d]
  refine sum_congr rfl fun I hi => ?_
  rw [part,Z,mul_sum]
  refine sum_congr rfl fun J hj => ?_
  rw [card_union_of_disjoint (d.mono (mem_family.mp hi).1
    ((mem_family.mp hj).1.trans (allowed_sub ..))),pow_add]

theorem part_A (G : V → V → Prop) (d : Disjoint A B) (t : ℝ) :
    mass G (A ∪ B) A t = ∑ I ∈ family G A, part G t B I * #I := by
  rw [mass,split_sum G d]
  refine sum_congr rfl fun I hi => ?_
  rw [part,Z,mul_sum,sum_mul]
  refine sum_congr rfl fun J hj => ?_
  have u := (mem_family.mp hi).1
  have v := (mem_family.mp hj).1.trans (allowed_sub G I B)
  rw [card_union_of_disjoint (d.mono u v),pow_add,(recover d u v).1]

theorem part_B (G : V → V → Prop) (d : Disjoint A B) (t : ℝ) :
    mass G (A ∪ B) B t = ∑ I ∈ family G A, t^#I * Y G (allowed G I B) t := by
  rw [mass,split_sum G d]
  refine sum_congr rfl fun I hi => ?_
  rw [Y,mul_sum]
  refine sum_congr rfl fun J hj => ?_
  have u := (mem_family.mp hi).1
  have v := (mem_family.mp hj).1.trans (allowed_sub G I B)
  rw [card_union_of_disjoint (d.mono u v),pow_add,(recover d u v).2,mul_assoc]

theorem part_term (h : Sparse G B D) (I : Finset V) (ht : 0 < t) (hs : 0 < s) :
    part G t B I * (log (part G t B I) - log ((t/s)^#I)) ≤
    log s * (part G t B I * #I) + (1+(1+D)*t) * (t^#I * Y G (allowed G I B) t) := by
  have z := Z_pos G (allowed G I B) ht
  have a := mul_le_mul_of_nonneg_right (Z_upper G (allowed G I B) ht) z.le
  rw [mul_comm (#(allowed G I B) : ℝ)] at a
  have u := a.trans ((h.sub (allowed_sub ..)).moment ht)
  rw [part,log_mul (by positivity) z.ne',log_pow,log_pow,log_div ht.ne' hs.ne']
  linarith only [mul_le_mul_of_nonneg_left u (pow_nonneg ht.le #I)]

theorem comparison (h : Sparse G B D) (d : Disjoint A B) (ht : 0 < t) (hs : 0 < s) :
    Z G (A ∪ B) t * log (Z G (A ∪ B) t) ≤
    Z G (A ∪ B) t * log (Z G A (t/s)) + log s * mass G (A ∪ B) A t +
      (1+(1+D)*t) * mass G (A ∪ B) B t := by
  have c := compare_sum (family G A) (part G t B) (fun I => (t/s)^#I)
    (fun _ _ => mul_pos (pow_pos ht _) (Z_pos G _ ht)) (fun _ _ => by positivity)
    (Z_pos G (A ∪ B) ht) (Z_pos G A (div_pos ht hs))
    (part_Z G d t).symm rfl
  have r := sum_le_sum (s := family G A) fun I _ => part_term h I ht hs
  rw [sum_add_distrib,← mul_sum,← mul_sum,← part_A G d,← part_B G d] at r
  linarith only [r,c]

#print axioms comparison
end Bounds112.HardCore
