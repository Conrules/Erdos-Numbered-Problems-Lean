import ErdosGraph3.BipartiteReciprocal

/-!
# Second moment of translated quadratic characters

For distinct a,b, use the permutation x ↦ 1+(b−a)/(x+a),
with the field convention for division by zero. The extra
term at x=−a accounts for the correlation −1. No estimate
on higher character sums is needed.
-/

noncomputable section
namespace Bounds558.Signs
open Finset
open scoped Classical

variable {I K : Type} [Fintype I] [Field K] [Fintype K] [DecidableEq K]
  {S : I → I → ℤ} {a : I → K}

local notation "χ" => quadraticChar K

theorem permuted (odd : ringChar K ≠ 2) {f : K → K} (hf : Function.Injective f) :
    ∑ x, χ (f x) = 0 := by
  let e := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  exact (e.sum_comp χ).trans (quadraticChar_sum_zero odd)

theorem correlation (odd : ringChar K ≠ 2) {u v : K} (ne : u ≠ v) :
    ∑ x, χ (x+u)*χ (x+v) = -1 := by
  let f (x : K) := 1+(v-u)*(x+u)⁻¹
  have inj : Function.Injective f := by
    intro x y h
    exact add_right_cancel (inv_injective
      (mul_left_cancel₀ (sub_ne_zero.mpr ne.symm) (add_left_cancel h)))
  have c (x : K) (_ : x ∈ univ) : χ (x+u)*χ (x+v) =
      χ (f x) - if x = -u then 1 else 0 := by
    by_cases e : x = -u
    · subst x; simp [f]
    have z : x+u ≠ 0 := fun a => e (eq_neg_of_add_eq_zero_left a)
    have g : (x+v)*(x+u) = f x * (x+u)^2 := by
      unfold f
      field_simp
      ring
    rw [if_neg e,sub_zero,mul_comm,← map_mul,g,map_mul,quadraticChar_sq_one' z,mul_one]
  rw [sum_congr rfl c,sum_sub_distrib,permuted odd inj,sum_ite_eq',if_pos (mem_univ _)]
  norm_num

def bias (A : Finset K) (x : K) := ∑ y ∈ A, χ (x+y)

theorem energy (odd : ringChar K ≠ 2) (A : Finset K) :
    (∑ x, bias A x ^ 2) ≤ (#A:ℤ) * Fintype.card K := by
  have e (i j : K) :
      (∑ x, χ (x+i) * χ (x+j)) ≤ if i = j then (Fintype.card K:ℤ) else 0 := by
    by_cases u : i = j
    · subst j
      rw [if_pos rfl]
      calc
        _ ≤ ∑ _ : K, (1:ℤ) := by
          refine sum_le_sum fun x _ => ?_
          by_cases z : x+i = 0
          · simp [z]
          exact (show χ (x+i) * χ (x+i) = 1 by rw [← sq,quadraticChar_sq_one z]).le
        _ = _ := by simp
    rw [if_neg u,correlation odd u]
    decide
  have v (x : K) : bias A x ^ 2 = ∑ i ∈ A, ∑ j ∈ A, χ (x+i)*χ (x+j) := by
    rw [bias,sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [v]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ A, (Fintype.card K:ℤ) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      apply (sum_le_sum fun j (_ : j ∈ A) => e i j).trans
      rw [sum_ite_eq,if_pos hi]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem signed_hit {s : ℤ} (hs : s = 1 ∨ s = -1) (x : K) :
    2*(if χ x = s then 1 else 0) + (if x = 0 then 1 else 0) = 1+s*χ x := by
  by_cases h : x = 0
  · rcases hs with rfl|rfl <;> norm_num [h]
  rcases quadraticChar_dichotomy h with w|w <;> rcases hs with rfl|rfl <;>
    norm_num [w,h]

def bin (s : ℤ) (x : K) (A : Finset K) := A.filter fun y => χ (x+y) = s

theorem retain {s : ℤ} {R n : ℕ} (hs : s = 1 ∨ s = -1)
    {x : K} {A : Finset K} (h : 2*n+R+1 ≤ #A)
    (small : bias A x ^ 2 ≤ (R:ℤ)^2) : n ≤ #(bin s x A) := by
  have c (y : K) (_ : y ∈ A) :
      2*(if χ (x+y) = s then (1:ℤ) else 0) + (if -x = y then 1 else 0) = 1+s*χ (x+y) := by
    simp only [show -x = y ↔ x+y = 0 by rw [neg_eq_iff_add_eq_zero]]
    exact signed_hit hs _
  have w := sum_congr rfl c
  have g : (∑ y ∈ A, if χ (x+y) = s then (1:ℤ) else 0) = #(bin s x A) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [sum_add_distrib,← Finset.mul_sum,g,sum_ite_eq,sum_add_distrib,sum_const,nsmul_eq_mul,
    mul_one,← Finset.mul_sum] at w
  have u : -(R:ℤ) ≤ s*bias A x := by
    rcases hs with rfl|rfl <;> nlinarith
  unfold bias at u
  split at w <;> omega

def initial (K : Type) [Field K] [Fintype K] [DecidableEq K] (s : ℤ) :=
  univ.filter fun x : K => quadraticChar K (x+x) = s

theorem start_size (odd : ringChar K ≠ 2) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    2*#(initial K s)+1 = Fintype.card K := by
  have nz : (2:K) ≠ 0 := Ring.two_ne_zero odd
  have inj : Function.Injective (fun x : K => x+x) := by
    intro x y e
    exact mul_left_cancel₀ nz (by rw [two_mul,two_mul]; exact e)
  have c (x : K) (_ : x ∈ univ) :
      2*(if χ (x+x) = s then (1:ℤ) else 0) + (if x = 0 then 1 else 0) = 1+s*χ (x+x) := by
    have e : x+x = 0 ↔ x = 0 := by rw [← two_mul,mul_eq_zero,or_iff_right nz]
    simpa only [e] using signed_hit hs (x+x)
  have w := sum_congr rfl c
  have g : (∑ x : K, if χ (x+x) = s then (1:ℤ) else 0) = #(initial K s) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [sum_add_distrib,← Finset.mul_sum,g,sum_ite_eq',if_pos (mem_univ _),sum_add_distrib,
    sum_const,nsmul_eq_mul,card_univ,mul_one,← Finset.mul_sum,permuted odd inj,
    mul_zero,add_zero] at w
  exact_mod_cast w

#print axioms energy
#print axioms retain
#print axioms start_size
end Bounds558.Signs
