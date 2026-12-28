import ErdosGraph3.CubeMoment
import ErdosGraph3.CubeThinning
import Mathlib.Tactic.FieldSimp

/-!
# A tunable linear bound for the bias of an edited rule

For a real parameter 0 < t ≤ 1/2 the bias is discounted by 2t
and by (2/t - 2) times the edit distance. This is the tangent
bound adapted to a target error of order t². The diagonal term
is absorbed when Nt ≥ 1.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {N : ℕ} {t : ℝ}

def price (t : ℝ) (N : ℕ) : ℝ := (2/t - 2) * N

def discount (t : ℝ) (N : ℕ) (f g : Rules V) (i : V) :=
  (N : ℝ) * bias f i - 2 * N * t - price t N * err f g i

theorem price_nn (a : 0 < t) (b : 2*t ≤ 1) (N : ℕ) : 0 ≤ price t N :=
  mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ a).mpr (by linarith))) (Nat.cast_nonneg _)

theorem discount_le (a : 0 < t) (b : 2*t ≤ 1) (N : ℕ) (f g : Rules V) (i : V) :
    discount t N f g i ≤ N :=
  (sub_le_self _ (mul_nonneg (price_nn a b _) (err_nn _ _ _))).trans
    ((sub_le_self _ (by positivity)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (bias_le _ _)))

theorem discounted (a : 0 < t) (b : 2*t ≤ 1) (N : ℕ) (f g : Rules V) (i : V) :
    t * discount t N f g i ≤
      t * ((N : ℝ) * bias g i) - 2 * N * t^2 - 2 * N * del f g i := by
  have v := mul_le_mul_of_nonneg_left (del_le f g i)
    (mul_nonneg (show (0 : ℝ) ≤ 2*N by positivity) (sub_nonneg.mpr b))
  have e : t * price t N = (2-2*t) * N := by
    rw [price,← mul_assoc,mul_sub,mul_div_cancel₀ _ a.ne',mul_comm t]
  rw [discount,mul_sub,← mul_assoc t (price _ _),e]
  linear_combination v + t * N * del_transfer f g i

theorem tangent (b : 1 ≤ (N : ℝ)*t) {P D m : ℝ}
    (p : 0 < m) (c : m = (N : ℝ)^2) (h : P^2 ≤ m * (1+D)) :
    4 * N * t * P + m * (2*t-2*N*t^2) - 2 * N * D ≤ 4*m*t := by
  have q : 2*t*P ≤ m*t^2 + 1 + D := by
    apply (mul_le_mul_iff_right₀ p).mp
    linarith only [sq_nonneg (P-m*t),h]
  have r : (N : ℝ) ≤ m*t := by
    rw [c]
    nlinarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg N)]
  linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg N),r]

variable [LinearOrder V] {I J : Finset V} {T : Finset (Block I)} {f g : Rules V}

theorem Packed.discount (w : Packed (N^2) T J) (m : T.card = N^2)
    (pn : 0 < N) (a : 0 < t) (b : 2*t ≤ 1) (r : 1 ≤ (N : ℝ)*t)
    (q : SquareFree I f) (h : Blind I f) (c : Blind I g) (s : SideSymmetric I g) :
    (∑ A ∈ T, Bounds86.discount t N f g A.p) ≤ 4*T.card := by
  have e (A : Block I) (ha : A ∈ T) :
      t * Bounds86.discount t N f g A.p ≤
        4 * N * t * (uniform V).E (A.pressure g N) + (2*t-2*N*t^2) -
        2 * N * del f g A.p := by
    have u := mul_le_mul_of_nonneg_left (A.pressure_bias g c pn (w.left _ ha)
      (w.right _ ha)) a.le
    linear_combination discounted a b N f g A.p + u
  have v := sum_le_sum e
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,
    nsmul_eq_mul] at v
  have z := tangent r (by rw [m]; positivity : 0 < (T.card : ℝ))
    (by rw [m,Nat.cast_pow]) (w.moment pn q h c s)
  exact (mul_le_mul_iff_right₀ a).mp ((v.trans z).trans_eq (by ring))

def blockSize (N : ℕ) := N * (N^2 * (2*N^2+1))

theorem side_discount (pn : 0 < N) (a : 0 < t) (b : 2*t ≤ 1) (r : 1 ≤ (N : ℝ)*t)
    (size : blockSize N ≤ I.card) (q : SquareFree I f) (h : Blind I f)
    (c : Blind I g) (s : SideSymmetric I g) :
    (∑ i ∈ I, discount t N f g i) ≤ 8 * I.card := by
  by_contra! high
  have z : ((7 : ℝ)+1)*I.card < ∑ i ∈ I, discount t N f g i := by linarith
  have l := many_large (fun i _ => discount_le a b N f g i) (by norm_num)
    (show N * (N^2 * (2*N^2+1)) ≤ I.card from size) z
  obtain ⟨T,m,w⟩ := pack (filter_subset _ _) _ _ l
  have e := w.discount m pn a b r q h c s
  have v := sum_lt_sum_of_nonempty (card_pos.mp (by rw [m]; positivity : 0 < T.card))
    (fun A ha => (mem_filter.mp (w.inside A ha A.center)).2)
  rw [sum_const,nsmul_eq_mul] at v
  linarith only [e,v,Nat.cast_nonneg (α := ℝ) T.card]

#print axioms discounted
#print axioms Packed.discount
#print axioms side_discount
end Bounds86
