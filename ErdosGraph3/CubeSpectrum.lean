import ErdosGraph3.CubeWalsh

/-!
# Truncating projections onto bounded families of parity masks

A bounded function has at most R² Fourier coefficients of size
at least 1/R. Thus every projection onto K masks can be uniformly
approximated to within 1/N by using at most K entries of a fixed
list of at most (NK)² coefficients.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {N K : ℕ}

def coeff (u : Finset V → ℝ) (S : Finset V) :=
  (uniform V).E (fun x => u x * walsh S x)

def proj (T : Finset (Finset V)) (u : Finset V → ℝ) (x : Finset V) :=
  ∑ S ∈ T, coeff u S * walsh S x

theorem proj_inner (T : Finset (Finset V)) (u v : Finset V → ℝ) :
    (uniform V).E (fun x => v x * proj T u x) = ∑ S ∈ T, coeff u S * coeff v S := by
  simp only [proj,mul_sum]
  rw [mean_sum T (fun S x => v x * (coeff u S * walsh S x))]
  apply sum_congr rfl
  intro S _
  simp only [mul_left_comm (v _) (coeff u S), (uniform V).left]
  rfl

theorem proj_coeff (T : Finset (Finset V)) (u : Finset V → ℝ) (S : Finset V) :
    coeff (proj T u) S = if S ∈ T then coeff u S else 0 := by
  rw [coeff]
  simp only [proj,sum_mul,mul_assoc]
  rw [mean_sum T (fun R x => coeff u R * (walsh R x * walsh S x))]
  simp only [(uniform V).left,walsh_orthogonal]
  simp

theorem bessel (T : Finset (Finset V)) (u : Finset V → ℝ) :
    (∑ S ∈ T, (coeff u S)^2) ≤ (uniform V).E (fun x => u x ^ 2) := by
  have a := proj_inner T u u
  have b := proj_inner T u (proj T u)
  have e (S : Finset V) (h : S ∈ T) : coeff u S * coeff (proj T u) S = coeff u S * coeff u S :=
    by rw [proj_coeff,if_pos h]
  rw [sum_congr rfl e] at b
  have h (x : Finset V) : 2*(u x * proj T u x) ≤ u x ^ 2 + proj T u x * proj T u x := by
    linarith only [sq_nonneg (u x - proj T u x)]
  have v := (uniform V).mono h
  rw [(uniform V).left,(uniform V).add,a,b] at v
  simp only [← sq] at v
  linarith only [v]

def heavy (R : ℕ) (u : Finset V → ℝ) :=
  univ.filter (fun S => 1 ≤ (R : ℝ) * |coeff u S|)

@[simp] theorem mem_heavy {R : ℕ} {u : Finset V → ℝ} {S : Finset V} :
    S ∈ heavy R u ↔ 1 ≤ (R : ℝ) * |coeff u S| := by simp [heavy]

theorem heavy_card (R : ℕ) {u : Finset V → ℝ} (h : ∀ x, u x ^ 2 ≤ 1) :
    (heavy R u).card ≤ R^2 := by
  have e (S : Finset V) (m : S ∈ heavy R u) :
      (1 : ℝ) ≤ (R : ℝ)^2 * (coeff u S)^2 := by
    have t := one_le_pow₀ (mem_heavy.mp m) (n := 2)
    rwa [mul_pow,sq_abs] at t
  have v := sum_le_sum e
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at v
  have z := (bessel (heavy R u) u).trans ((uniform V).le h)
  have w := v.trans (mul_le_of_le_one_right (sq_nonneg _) z)
  exact_mod_cast w

theorem proj_trim (p : 0 < K) (N : ℕ) {T : Finset (Finset V)} (l : T.card ≤ K)
    (u : Finset V → ℝ) (x : Finset V) :
    |(N : ℝ) * proj T u x - N * proj (T ∩ heavy (N*K) u) u x| ≤ 1 := by
  let A := heavy (N*K) u
  have a : proj T u x = proj (T ∩ A) u x + proj (T \ A) u x :=
    (sum_inter_add_sum_sdiff T A (fun S => coeff u S * walsh S x)).symm
  rw [a,mul_add,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg N)]
  have e (S : Finset V) (h : S ∈ T \ A) :
      ((N : ℝ)*K) * |coeff u S * walsh S x| ≤ 1 := by
    rw [abs_mul,walsh_abs,mul_one,← Nat.cast_mul]
    exact (lt_of_not_ge (mt mem_heavy.mpr (mem_sdiff.mp h).2)).le
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (K : ℝ))).mp
  rw [← mul_assoc,mul_comm (K : ℝ),mul_one]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum e).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card sdiff_subset).trans l

#print axioms proj_inner
#print axioms bessel
#print axioms heavy_card
#print axioms proj_trim
end Bounds86
