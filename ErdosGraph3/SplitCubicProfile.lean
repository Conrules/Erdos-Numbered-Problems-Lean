import ErdosGraph3.SplitCubicIndices

/-!
# Exact scalar moment expansion

Under a product base, the common copies yield powers of a
single joint difference. Each private list yields powers of
a separate half-sum. This identity holds also for signed data.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {H : Type} [Fintype H] {m r q : ℕ}

def joint (b : H → ℝ) (v : Fin q → H → ℝ) :=
  ∑ h, b h * ∏ a, (v a h - 1)/2

def spare (b v : H → ℝ) := ∑ h, b h * ((v h + 1)/2)

def value (m r : ℕ) (b : H → ℝ) (v : Fin q → H → ℝ) :=
  joint b v ^ m * ∏ a, spare b (v a) ^ r

def choice (v : Fin q → H → ℝ) (l : Total m r q) (h : H) :=
  match l with
  | .inl _ => ∏ a, (v a h - 1)/2
  | .inr (a,_) => (v a h + 1)/2

omit [Fintype H] in
theorem order (v : Fin q → H → ℝ) (u : Total m r q → H) :
    ∏ a, strip a (v a) u = ∏ l, choice v l (u l) := by
  simp only [strip_eq,prod_mul_distrib,Fintype.prod_sum_type,Fintype.prod_prod_type,choice]
  rw [Finset.prod_comm]

theorem expansion (b : H → ℝ) (v : Fin q → H → ℝ) (m r : ℕ) :
    ∑ u : Total m r q → H, iid b u * ∏ a, strip a (v a) u = value m r b v := by
  simp only [order,iid,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (l : Total m r q) h => b h * choice v l h),
    Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [value,joint,spare,choice,prod_const,card_univ,Fintype.card_fin]

#print axioms order
#print axioms expansion
end Bounds562.Cubic
