import ErdosGraph3.RadoOccupation
import ErdosGraph3.RadoParameter

/-!
# Local occupancy with a real maximum degree bound

The first statement keeps the weighted first moment on the right.
A simple choice of the local test gives a lower bound for this
moment. The estimate is useful on a part of a neighbourhood that
may contain some edges.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical
variable {V : Type} {G : V → V → Prop} {I S T : Finset V} {a b c D t : ℝ} {k : ℕ}

def Sparse (G : V → V → Prop) (S : Finset V) (D : ℝ) : Prop :=
  ∀ x ∈ S, (degree G x S : ℝ) ≤ D

theorem Sparse.sub (h : Sparse G S D) (s : T ⊆ S) : Sparse G T D := by
  intro x hx
  have b : degree G x T ≤ degree G x S := card_le_card (filter_subset_filter _ s)
  exact (Nat.cast_le.mpr b).trans (h x (s hx))

theorem Sparse.score (h : Sparse G S D) (hi : I ∈ family G S) (a : ℝ) (hb : 0 ≤ b) :
    ∑ x ∈ S, HardCore.score x (rim G x S) a b I ≤ (a+D*b) * (#I : ℝ) := by
  have sub := (mem_family.mp hi).1
  rw [score_total G a b sub]
  have j : (edges G I S : ℝ) ≤ (#I : ℝ)*D := by
    rw [edges,Nat.cast_sum]
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := I) (fun x hx => h x (sub hx))
  linarith only [mul_le_mul_of_nonneg_left j hb]

theorem Sparse.weighted (h : Sparse G S D) (ht : 0 < t) (hb : 0 ≤ b)
    (test : ∀ x ∈ S, ∀ R ⊆ rim G x S, c*(t+Z G R t) ≤ a*t + b*Y G R t) :
    (c*(#S : ℝ))*Z G S t ≤ (a+D*b)*Y G S t := by
  have e := sum_nonneg (s := S) fun x hx => score_nonneg ht hx (test x hx)
  rw [sum_comm] at e
  apply sub_nonneg.mp
  apply le_trans e
  rw [Z,Y,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun I hi => ?_
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have r := mul_le_mul_of_nonneg_left (h.score hi a hb) (pow_nonneg ht.le #I)
  linarith only [r]

theorem Sparse.order (h : Sparse G S D) (ht : 0 < t) (hb : 0 ≤ b) (hp : 0 ≤ a+D*b)
    (cap : ∀ I ⊆ S, Independent G I → #I ≤ k)
    (test : ∀ x ∈ S, ∀ R ⊆ rim G x S, c*(t+Z G R t) ≤ a*t + b*Y G R t) :
    c*(#S : ℝ) ≤ k*(a+D*b) := by
  have e : Y G S t ≤ k * Z G S t := by
    rw [Y,Z,mul_sum]
    refine sum_le_sum fun I hi => ?_
    rw [mul_comm (k : ℝ)]
    have p := mem_family.mp hi
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cap I p.1 p.2)) (pow_nonneg ht.le _)
  apply le_of_mul_le_mul_right _ (Z_pos G S ht)
  linarith only [h.weighted ht hb test,mul_le_mul_of_nonneg_left e hp]

theorem empty_contribution (G : V → V → Prop) (S : Finset V) (ht : 0 < t) :
    Z G S t ≤ 1 + Y G S t := by
  have h : ∅ ∈ family G S := by simp [Independent]
  rw [Z,Y,← sum_erase_add _ _ h,← sum_erase_add _ (fun I : Finset V => t^#I * (#I : ℝ)) h,
    card_empty,pow_zero,Nat.cast_zero,mul_zero,add_zero,add_comm (1 : ℝ)]
  apply add_le_add_left
  refine sum_le_sum fun I hi => ?_
  have a : (1 : ℝ) ≤ #I := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hi).1)
  exact le_mul_of_one_le_right (pow_nonneg ht.le _) a

theorem Sparse.moment (h : Sparse G S D) (ht : 0 < t) :
    (t * (#S : ℝ)) * Z G S t ≤ (1+(1+D)*t) * Y G S t := by
  rw [show 1+(1+D)*t = 1+t+D*t by ring]
  apply h.weighted ht ht.le
  intro x _ R _
  linarith only [mul_le_mul_of_nonneg_left (empty_contribution G R ht) ht.le]

#print axioms Sparse.weighted
#print axioms Sparse.moment
end Bounds112.HardCore
