import ErdosGraph3.PlaneMeanMask

/-!
# A joint exponential moment

For disjoint sets T and U, requiring all points of T to be
chosen costs a factor of p^|T|. The exponential moment on
U is unchanged. The real parameter t may be negative.
-/

noncomputable section
namespace Bounds1159.Sample
open Finset Filter Real
open scoped Classical

variable {P : Type} [Fintype P] {p t x a b : ℝ}
  {S T U : Finset P} {f g : Finset P → ℝ}

def tested (T U : Finset P) (t : ℝ) (S : Finset P) :=
  if T ⊆ S then exp (t*(U ∩ S).card) else 0

lemma expand (S T U : Finset P) (p t : ℝ) :
    (∏ x ∈ S, p*mask U (exp t) x) * (∏ x ∈ Sᶜ, (1-p)*mask T 0 x) =
      coin p S * tested T U t S := by
  rw [prod_mul_distrib,prod_mul_distrib,active,inactive,coin,tested]
  by_cases h : T ⊆ S
  · rw [if_pos h,if_pos h,← exp_nat_mul,mul_comm t]
    ring
  rw [if_neg h,if_neg h,mul_zero,mul_zero,mul_zero]

omit [Fintype P] in
lemma pointwise (h : Disjoint T U) (p t : ℝ) (x : P) :
    p*mask U (exp t) x + (1-p)*mask T 0 x =
      mask T p x * mask U (1+p*(exp t-1)) x := by
  by_cases v : x ∈ T
  · have b := disjoint_left.mp h v
    simp [mask,v,b]
  by_cases u : x ∈ U <;> simp [mask,u,v]
  ring

theorem exponential (h : Disjoint T U) (p t : ℝ) :
    mean p (tested T U t) = p^T.card*(1+p*(exp t-1))^U.card := by
  unfold mean
  simp_rw [← expand]
  rw [← Fintype.prod_add (fun x => p*mask U (exp t) x) (fun x => (1-p)*mask T 0 x)]
  simp_rw [pointwise h]
  rw [prod_mul_distrib,full,full]
#print axioms expand
#print axioms pointwise
#print axioms exponential
end Bounds1159.Sample
