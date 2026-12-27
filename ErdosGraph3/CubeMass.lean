import ErdosGraph3.CubeFreeze

/-!
# Transferring exceptional-direction bounds across a restriction

If every restriction has fewer than K exceptional directions at
half the bias threshold, the mean bias on the original directions
is small. Thus a large set whose members all exceeded the original
threshold cannot have such restrictions.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {I J : Finset V} {N K : ℕ} {f : Rules V}

/-- Directions with bias at least 7/N. -/
def exceptional (N : ℕ) (I : Finset V) (f : Rules V) :=
  I.filter fun i => 7 ≤ (N : ℝ) * bias f i

theorem sum_upper (h : (exceptional N I f).card < K) :
    (N : ℝ) * (∑ i ∈ I, bias f i) ≤ 7 * I.card + (N : ℝ) * K := by
  have b (i : V) : (N : ℝ) * bias f i ≤
      7 + (N : ℝ) * (if 7 ≤ (N : ℝ) * bias f i then 1 else 0) := by
    split
    · linarith [mul_le_mul_of_nonneg_left (bias_le f i) (Nat.cast_nonneg (α := ℝ) N)]
    · linarith
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => b i)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one,mul_comm (I.card : ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr h.le) (Nat.cast_nonneg _))

theorem sum_lower (p : ∀ i ∈ J, 7 ≤ (N : ℝ) * bias f i) :
    7 * (J.card : ℝ) ≤ N * (∑ i ∈ J, bias f i) := by
  rw [mul_sum,mul_comm]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum p

variable [LinearOrder V]

theorem face_upper {a : Rules V} (b : J ⊆ I)
    (h : ∀ x, (exceptional N J (eval J (face I J x a))).card < K) :
    (N : ℝ) * (∑ i ∈ J, bias (eval I a) i) ≤ 7 * J.card + (N : ℝ) * K := by
  have p := (uniform V).le (fun x => sum_upper (h x))
  rw [(uniform V).left,mean_sum J (fun i x => bias (eval J (face I J x a)) i)] at p
  have e := sum_congr (rfl : J = J) (fun i hi => bias_face b a hi)
  rw [e] at p
  exact p

theorem thin_contradiction {a : Rules V} (b : J ⊆ I)
    (h : ∀ x, (exceptional (2*N) J (eval J (face I J x a))).card < K)
    (p : ∀ i ∈ J, 7 ≤ (N : ℝ) * bias (eval I a) i)
    (big : N*K + 1 ≤ J.card) : False := by
  have r := face_upper b h
  rw [Nat.cast_mul,Nat.cast_ofNat] at r
  have t : (N : ℝ)*K < J.card := by exact_mod_cast (show N*K < J.card by omega)
  linarith only [sum_lower p,t,r,Nat.cast_nonneg (α := ℝ) J.card]

#print axioms sum_upper
#print axioms face_upper
#print axioms thin_contradiction
end Bounds86
