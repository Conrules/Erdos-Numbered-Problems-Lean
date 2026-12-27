import ErdosGraph3.BipartiteWalsh

/-!
# A signed second moment for a four-block construction

Use weights u(y) in {1,−1} on the selected columns A. For
W(x) = ∑ u(y) χ(x+y) the exact squared norm is
q |A| − (∑ u(y))². In particular this handles a switch of
signs on an induced set without replacing it by a smaller set.
-/

noncomputable section
namespace Bounds558.Signs
open Finset
open scoped Classical

variable {I K : Type} [Fintype I] [Field K] [Fintype K] [DecidableEq K]
  {S : I → I → ℤ} {a : I → K}

local notation "χ" => quadraticChar K

def weighted (A : Finset K) (u : K → ℤ) (x : K) :=
  ∑ y ∈ A, u y * χ (x+y)

theorem col_sq (a : K) :
    (∑ x, χ (x+a)^2) + 1 = (Fintype.card K:ℤ) := by
  have f (x : K) (_ : x ∈ univ) :
      χ (x+a)^2 + (if x = -a then 1 else 0) = 1 := by
    by_cases h : x = -a
    · subst x; simp
    have z : x+a ≠ 0 := fun w => h (eq_neg_of_add_eq_zero_left w)
    rw [if_neg h,quadraticChar_sq_one z,add_zero]
  have w := sum_congr rfl f
  rwa [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),sum_const,card_univ,
    nsmul_eq_mul,mul_one] at w

theorem exact_energy (odd : ringChar K ≠ 2) (A : Finset K) (u : K → ℤ)
    (unit : ∀ y ∈ A, u y ^ 2 = 1) :
    (∑ x, weighted A u x ^ 2) + (∑ y ∈ A, u y)^2 =
      (#A:ℤ) * Fintype.card K := by
  have f (i : K) (hi : i ∈ A) (j : K) :
      (∑ x, (u i * χ (x+i)) * (u j * χ (x+j))) + u i * u j =
        if i = j then (Fintype.card K:ℤ) else 0 := by
    have c (x : K) : (u i * χ (x+i)) * (u j * χ (x+j)) =
        (u i * u j)*(χ (x+i)*χ (x+j)) := by ring
    simp_rw [c]
    rw [← Finset.mul_sum]
    by_cases e : i = j
    · subst j
      rw [if_pos rfl,← sq,unit i hi,one_mul]
      simp only [← sq,col_sq]
    rw [if_neg e,correlation odd e]
    ring
  have d (v : K → ℤ) : (∑ i ∈ A, v i)^2 = ∑ i ∈ A, ∑ j ∈ A, v i * v j := by
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  have b (x : K) : weighted A u x ^ 2 =
      ∑ i ∈ A, ∑ j ∈ A, (u i * χ (x+i)) * (u j * χ (x+j)) := d _
  simp_rw [b]
  rw [sum_comm,d u,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ A, (Fintype.card K:ℤ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm,← sum_add_distrib,sum_congr rfl (fun j _ => f i hi j),
        sum_ite_eq,if_pos hi]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

def Signed (s : ℤ) : Prop := s = 1 ∨ s = -1

theorem Signed.squared {s : ℤ} (u : Signed s) : s^2 = 1 := sq_eq_one_iff.mpr u

theorem Signed.mul {s t : ℤ} (hs : Signed s) (ht : Signed t) : Signed (s*t) :=
  sq_eq_one_iff.mp (by rw [mul_pow,hs.squared,ht.squared,mul_one])

theorem Signed.neg {s : ℤ} (hs : Signed s) : Signed (-s) :=
  sq_eq_one_iff.mp (by rw [neg_sq,hs.squared])

theorem Signed.ne {s : ℤ} (hs : Signed s) : s ≠ 0 := by rcases hs with rfl|rfl <;> decide

theorem signed_of_ne {x : K} (h : x ≠ 0) : Signed (χ x) := quadraticChar_dichotomy h

#print axioms exact_energy
end Bounds558.Signs
