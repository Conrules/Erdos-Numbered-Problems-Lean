import ErdosGraph3.SparseRankBias

/-!
# A logarithmic gain with no coprimality condition

For a positive denominator a not dividing b, impose the strict
rank inequality simultaneously at every order up to r+b. This
includes the logarithmic lower bound for the generalized Brown–
Erdős–Sós problem. For related results see Shangguan–Tamo
(arXiv:1902.05903) and Bennett–Delcourt–Li–Postle
(arXiv:2212.10542). Here the proof uses the independent set
estimate in SparseSetExtract directly.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

open Filter

variable {a b r k n m s t : ℕ} {δ L p c x : ℝ}

def scale (a b r : ℕ) : ℝ := 2*(cap r (r+b):ℝ)*a

def loss (a b r : ℕ) : ℝ :=
  (scale a b r*price a b r)^((a:ℝ)⁻¹) * (44*(base r:ℝ)*((a+1:ℕ):ℝ))

lemma scale_pos (ha : 0 < a) (b r : ℕ) : 0 < scale a b r := by
  have := cap_pos r (r+b)
  unfold scale
  positivity

lemma loss_pos (ha : 0 < a) (b r : ℕ) : 0 < loss a b r := by
  have := base_pos r
  have := scale_pos ha b r
  have := zero_lt_one.trans_le (price_parts a b r).1
  unfold loss
  positivity

lemma rational_power (ha : 0 < a) (hn : 0 < n) (z : 0 < x) (w : x^a = n) (b r : ℕ) :
    (n:ℝ)^((r:ℝ)-(b:ℝ)/a) = unitSize r b n x := by
  have g : 0 < (n:ℝ) := by positivity
  rw [Real.rpow_sub g,Real.rpow_natCast,div_eq_inv_mul (b:ℝ) (a:ℝ),Real.rpow_mul_natCast g.le]
  rw [unitSize,← w,Real.pow_rpow_inv_natCast z.le ha.ne']

lemma log_root (ha : 0 < a) (w : 1 ≤ c) (v : c^a = Real.log n/scale a b r/price a b r) :
    (Real.log n)^((a:ℝ)⁻¹) = (scale a b r*price a b r)^((a:ℝ)⁻¹)*c := by
  have h := mul_pos (scale_pos ha b r) (zero_lt_one.trans_le (price_parts a b r).1)
  have t := div_div (Real.log n) (scale a b r) (price a b r)
  rw [t] at v
  have e : Real.log n = (scale a b r*price a b r)*c^a := by
    rw [v,mul_div_cancel₀ _ h.ne']
  rw [e,Real.mul_rpow h.le (by have : 0 ≤ c := zero_le_one.trans w; positivity),
    Real.pow_rpow_inv_natCast (zero_le_one.trans w) ha.ne']

theorem logarithmic_bound (ha : 0 < a) (hb : 0 < b) (d : ¬a ∣ b)
    (hn : 0 < n) (en : 2*r ≤ n) (h : scale a b r*price a b r ≤ Real.log n) :
    ∃ I ⊆ ambient r n, Strict a b r (r+b) I ∧
      (n:ℝ)^((r:ℝ)-(b:ℝ)/a)*(Real.log n)^((a:ℝ)⁻¹) ≤ loss a b r*#I := by
  let L := Real.log n/scale a b r
  let x := Real.exp (2*(cap r (r+b):ℝ)*L)
  have j := scale_pos ha b r
  have q : price a b r ≤ L := (le_div_iff₀ j).mpr (by rwa [mul_comm])
  obtain ⟨c,u,f,v⟩ := multiplier ha q
  have e : x^a = n := by
    unfold x
    rw [← Real.exp_nat_mul,
      show (a:ℝ)*(2*(cap r (r+b):ℝ)*L) = scale a b r * L by unfold scale; ring]
    exact (congrArg Real.exp (mul_div_cancel₀ _ j.ne')).trans (Real.exp_log (by positivity))
  obtain ⟨p,s⟩ := choose_bias hb q u f v rfl e
  obtain ⟨I,i,m,g⟩ := finite_bound hb d hn en s
  refine ⟨I,i,m,?_⟩
  have : 0 < price a b r := zero_lt_one.trans_le (price_parts a b r).1
  rw [rational_power ha hn (Real.exp_pos _) e,log_root ha u v,loss]
  exact (le_of_eq (by ring : unitSize r b n x * ((scale a b r*price a b r)^((a:ℝ)⁻¹)*c) =
    (scale a b r*price a b r)^((a:ℝ)⁻¹) * (c*unitSize r b n x))).trans
    ((mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (by ring))

theorem sparse_family (ha : 0 < a) (hb : 0 < b) (d : ¬a ∣ b) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ I ⊆ ambient r n, Strict a b r (r+b) I ∧
      (n:ℝ)^((r:ℝ)-(b:ℝ)/a)*(Real.log n)^((a:ℝ)⁻¹) ≤ loss a b r*#I := by
  have t : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*r),
    t.eventually (eventually_ge_atTop (scale a b r * price a b r))] with n hn en h
  exact logarithmic_bound ha hb d hn en h

#print axioms rational_power
#print axioms logarithmic_bound
#print axioms sparse_family
end Bounds766.Rank
