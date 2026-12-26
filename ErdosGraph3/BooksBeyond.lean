import ErdosGraph3.BooksDouble
import ErdosGraph3.BooksIntervals

/-!
# A first gap persisting past twice the starting order

For p > 1, A ≥ 0, C > 0, throughout [x,2x + A x/(log x)^p]
the relative gap exceeds C/(log x)^p, for a set of x with
divergent reciprocal sum. In particular the closed interval [x,2x]
is allowed.
-/

noncomputable section
namespace Bounds600
open Finset Filter Real
variable {p A C : ℝ} {m x : ℕ}

theorem doubling_cost (hm : 1 < m) (big : p ≤ log m) :
    unitLog p m ≤ 4*∑ i ∈ Ico m (2*m), unitLog p i/i := by
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply le_of_mul_le_mul_left _ pm
  rw [← mul_assoc,mul_comm (m:ℝ) 4,mul_sum]
  calc
    _ = ∑ _i ∈ Ico m (2*m), unitLog p m := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*m-m = m by omega]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨a,b⟩ := mem_Ico.mp hi
      exact log_cost hm big a b.le

def extra (p A : ℝ) (x : ℕ) : ℕ := ⌈A*((x:ℝ)*unitLog p x)⌉₊

theorem extra_cost (hp : 0 < p) (ha : 0 ≤ A) (hm : 1 < m)
    (large : 2 ≤ (m:ℝ)*unitLog p m) (mx : m ≤ x) (xm : x ≤ 2*m) :
    2*(1+(extra p A x:ℝ))/m ≤ (2+4*A)*unitLog p m := by
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have a : (x:ℝ)*unitLog p x ≤ 2*m*unitLog p m :=
    mul_le_mul (by exact_mod_cast xm) (unit_decreases hp hm mx)
      (unit_nonneg _ _) (by positivity)
  have b : (extra p A x:ℝ) < A*((x:ℝ)*unitLog p x)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg _) (unit_nonneg _ _)))
  rw [div_le_iff₀ pm]
  linarith only [b,large,mul_le_mul_of_nonneg_left a ha]

theorem double_strong (hp : 1 < p) (ha : 0 ≤ A) (hc : 0 < C) :
    Rich (Strong 2 (fun x => C*unitLog p x) (fun x => 2*(x+extra p A x))) := by
  let K := 2*C+2+4*A
  have pk : 0 ≤ K := by unfold K; positivity
  have pp := zero_lt_one.trans hp
  have pos : ∀ i : ℕ, 0 ≤ 4*K*(unitLog p i/i) :=
    fun i => mul_nonneg (by positivity) (div_nonneg (unit_nonneg p i) (Nat.cast_nonneg _))
  refine double_criterion _ _ pos ((log_series hp).mul_left (4*K)) ?_
  filter_upwards [eventually_gt_atTop 1,log_scale_start p,width_large p] with m hm big large
  refine ⟨mul_nonneg hc.le (unit_nonneg _ _),
    fun _ le => mul_le_mul_of_nonneg_left (unit_decreases pp hm le) hc.le,?_⟩
  intro x hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp hx
  rw [← mul_sum]
  calc
    _ ≤ K*unitLog p m := by unfold K; linarith only [extra_cost pp ha hm large lo hi]
    _ ≤ K*(4*∑ i ∈ Ico m (2*m), unitLog p i/i) :=
      mul_le_mul_of_nonneg_left (doubling_cost hm big) pk
    _ = _ := by ring

theorem beyond_double (hp : 1 < p) (ha : 0 ≤ A) (hc : 0 < C) :
    Rich (fun x => ∀ y : ℕ, x ≤ y → (y:ℝ) ≤ 2*x+A*x/(log x)^p →
      C*((threshold y 2:ℝ)-1)/(log x)^p <
        (threshold y 3:ℝ)-threshold y 2) := by
  apply (double_strong hp ha hc).mono
  refine Eventually.of_forall fun x h y xy hy => ?_
  have e : A*((x:ℝ)*unitLog p x) ≤ (extra p A x:ℝ) := Nat.le_ceil _
  unfold unitLog at e
  rw [div_eq_mul_inv] at hy
  have cap : (y:ℝ) ≤ 2*(x+(extra p A x:ℝ)) := by
    linarith only [hy,e,Nat.cast_nonneg (α := ℝ) (extra p A x)]
  have w := h y xy (by exact_mod_cast cap)
  rw [gap_cast,F_cast] at w
  unfold unitLog at w
  convert w using 1
  ring

#print axioms beyond_double
end Bounds600
