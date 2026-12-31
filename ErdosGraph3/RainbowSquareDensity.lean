import ErdosGraph3.RainbowSquareScale

/-!
# A strict bound below 7/12 for partial Latin squares

On n by n arrays with n symbols, summing the individual
bounds controls the row-degree second moment. Keeping the
small rounding error explicit yields a strict inequality.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {X Y : Type} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A : Finset X} {B : Finset Y} {i j : Fin n}
  {g : ℝ → ℝ} {ε δ z : ℝ}

open Filter

lemma Extended.full (h : Extended (profile 0) ε n) (t : Latin R c)
    (p : 0 < (n:ℝ)) (pe : 0 ≤ ε) (ha : #A = n) (hb : #B = n) :
    (weight R A B)^2 ≤
      91/200*(n:ℝ)^2*weight R A B + 13469/180000*(n:ℝ)^4 +
        n*weight R A B/2 + ε*n^4 := by
  have w := sum_le_sum (s := univ) fun i _ => h.final_strip t p pe ha hb i
  simp only [sum_add_distrib,← Finset.mul_sum,div_eq_mul_inv,← Finset.sum_mul,sum_size,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at w
  have b := t.row_second A B
  rw [ha] at b
  linarith only [b,mul_le_mul_of_nonneg_left w p.le]

lemma density_arith {N M : ℝ} (p : 1000000 ≤ N) (u : M ≤ N^2)
    (h : M^2 ≤ 91/200*N^2*M + 13469/180000*N^4 + N*M/2 + 1/1000000*N^4) :
    100000*M < 58329*N^2 := by
  have n : 0 < N := by linarith
  by_contra! k
  have t := mul_le_mul_of_nonneg_right k (sq_nonneg N)
  have w := sq_nonneg (M - 58329/100000*N^2)
  linarith only [h,t,w,mul_le_mul_of_nonneg_left u n.le,
    mul_le_mul_of_nonneg_right p (pow_pos n 3).le,pow_pos n 4]

theorem latin_density :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y : Type} {R : X → Y → Prop} {c : X → Y → Fin n},
      Latin R c → ∀ (A : Finset X) (B : Finset Y), #A = n → #B = n →
      100000 * weight R A B < 58329 * (n:ℝ)^2 := by
  have e := quadratic.extend (profile_range le_rfl (by norm_num))
    (show (0:ℝ) < 1/1000000 by norm_num)
  filter_upwards [e,eventually_ge_atTop 1000000] with n h hn
  intro X Y R c t A B a b
  have s : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith only [s]
  apply density_arith s _ (h.full t p (by norm_num) a b)
  simpa only [a,b,sq] using weight_le R A B

#print axioms Extended.full
#print axioms density_arith
#print axioms latin_density
end Bounds810
