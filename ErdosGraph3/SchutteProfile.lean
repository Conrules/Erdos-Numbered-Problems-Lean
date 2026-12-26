import ErdosGraph3.SchutteLoss
import ErdosGraph3.SchuttePropagate

/-!
# A finite profile for the overlap estimates

The coefficient and the logarithmic error are kept separately so one
proof works over a whole interval of thresholds.
-/

noncomputable section
namespace Bounds902.Sample
open Real Finset
variable {V : Type*} [Fintype V] {G : V → V → Prop}
    {n k N j : ℕ} {a b e : ℝ}

def Profile (G : V → V → Prop) (n k : ℕ) (a b : ℝ) : Prop :=
  ∀ ⦃R : Finset V⦄, Pool G n k R → a*n-b*log n ≤ (R.card:ℝ)

theorem Profile.double (base : Profile G n k a b) (T : Good G n) :
    Profile G n (k+1) (2*a) (2*b) := by
  rintro _ ⟨E,h,rfl⟩
  have c : Level G (E.card+1) ⌈a*n-b*log n⌉₊ := by
    intro U hu
    exact Nat.ceil_le.mpr (base ⟨U,by omega,rfl⟩)
  have count := T.double (by omega) c E rfl
  have le : (2:ℝ)*⌈a*n-b*log n⌉₊+1 ≤ (preds G E).card := by exact_mod_cast count
  linarith only [Nat.le_ceil (a*n-b*log n),le]

theorem Profile.toFloor (base : Profile G n k a b) (hb : 0 ≤ b) (err : log n ≤ e*n) :
    FloorAt G n k (a-b*e) := by
  intro R h
  linarith only [base h,mul_le_mul_of_nonneg_left err hb]

theorem uniform_log (large : N ≤ n) (pos : 0 < N) (scale : N ≤ 2^j)
    (h : (j:ℝ)*0.6931471808 ≤ e*N) (one : 1 ≤ e*N) : log n ≤ e*n := by
  have pn : (0:ℝ) < n := by exact_mod_cast (pos.trans_le large)
  have pN : (0:ℝ) < N := by positivity
  have big : (N:ℝ) ≤ n := by exact_mod_cast large
  have r := log_le_log pN (show (N:ℝ) ≤ 2^j by exact_mod_cast scale)
  rw [log_pow] at r
  have y := r.trans ((mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg _)).trans h)
  have f := log_le_sub_one_of_pos (div_pos pn pN)
  rw [log_div pn.ne' pN.ne'] at f
  have z : (n:ℝ)/N-1 ≤ e*(n-N:ℝ) := by
    rw [div_sub_one pN.ne',div_le_iff₀ pN]
    linarith only [mul_le_mul_of_nonneg_right one (sub_nonneg.mpr big)]
  linarith only [y,f,z]

theorem loss_ceiling (hn : 100000 ≤ n) : log n ≤ 0.00012*n :=
  uniform_log (j := 17) hn (by decide) (by decide) (by norm_num) (by norm_num)

theorem loss_nonneg (hn : 100000 ≤ n) : 0 ≤ log n :=
  log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))

end Bounds902.Sample
