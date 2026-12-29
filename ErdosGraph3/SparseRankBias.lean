import ErdosGraph3.SparseRankFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Selecting the Bernoulli bias

Choose x=exp(2BL), where B is the cap on the size of a sampled
family. It suffices to take p=c exp(L)/x^b. The restrictions
on c and L are independent of the number of vertices once
x^a=n has been imposed.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {a b r k n m s t : ℕ} {δ L p c x : ℝ}

def price (a b r : ℕ) : ℝ :=
  1 + 16*((a+1:ℕ):ℝ) + 4*(base r:ℝ)*count r (r+b)*cap r (r+b) +
    64*(base r:ℝ)*((a+1:ℕ):ℝ)*count r (r+b)

lemma price_parts (a b r : ℕ) :
    1 ≤ price a b r ∧ 16*((a+1:ℕ):ℝ) ≤ price a b r ∧
    4*(base r:ℝ)*count r (r+b)*cap r (r+b) ≤ price a b r ∧
    64*(base r:ℝ)*((a+1:ℕ):ℝ)*count r (r+b) ≤ price a b r := by
  unfold price
  have h : 0 ≤ 16*((a+1:ℕ):ℝ) := by positivity
  have j : 0 ≤ 4*(base r:ℝ)*count r (r+b)*cap r (r+b) := by positivity
  have m : 0 ≤ 64*(base r:ℝ)*((a+1:ℕ):ℝ)*count r (r+b) := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h,j,m]

lemma multiplier (a₀ : 0 < a) (h : price a b r ≤ L) :
    ∃ c : ℝ, 1 ≤ c ∧ c ≤ L ∧ c^a = L/price a b r := by
  let u := price a b r
  have g : 1 ≤ u := (price_parts a b r).1
  have t : 0 < u := zero_lt_one.trans_le g
  have f : 1 ≤ L/u := (one_le_div t).mpr h
  let c := (L/u)^((a:ℝ)⁻¹)
  have j : 1 ≤ c := Real.one_le_rpow f (by positivity)
  have e : c^a = L/u := Real.rpow_inv_natCast_pow (zero_le_one.trans f) a₀.ne'
  have m := (le_self_pow₀ j a₀.ne').trans_eq e
  exact ⟨c,j,m.trans (div_le_self (t.le.trans h) g),e⟩

lemma room_bound (w : 1 ≤ c) (h : c ≤ L)
    (e : Real.exp (2*(m:ℝ)*L) = x) :
    1 ≤ c*Real.exp L ∧ (c*Real.exp L)^m ≤ x := by
  have a : c ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  refine ⟨one_le_mul_of_one_le_of_one_le w (w.trans a),?_⟩
  have p : 0 ≤ c := zero_le_one.trans w
  calc
    _ ≤ (Real.exp L * Real.exp L)^m := by gcongr
    _ = _ := by rw [← Real.exp_add,← Real.exp_nat_mul,← e]; congr 1; ring

theorem choose_bias (t : 0 < b) (h : price a b r ≤ L) (w : 1 ≤ c)
    (j : c ≤ L) (v : c^a = L/price a b r)
    (e : Real.exp (2*(cap r (r+b):ℝ)*L) = x) (z : x^a = n) :
    ∃ p, Params a b r n x p (Real.exp (-L)) L c := by
  obtain ⟨g,h₁,h₂,h₃⟩ := price_parts a b r
  have l : 0 ≤ L := zero_le_one.trans (g.trans h)
  have u : 1 ≤ x := by rw [← e]; exact Real.one_le_exp_iff.mpr (by positivity)
  have i : 0 < x := zero_lt_one.trans_le u
  let p := c*Real.exp L/x^b
  obtain ⟨f,r₁⟩ := room_bound w j e
  have r₂ := le_self_pow₀ f (cap_pos r (r+b)).ne'
  have m : p*x^b = c*Real.exp L := div_mul_cancel₀ _ (by positivity)
  have cp : 0 ≤ c := zero_le_one.trans w
  refine ⟨p,u,z,div_nonneg (mul_nonneg cp (Real.exp_pos _).le) (by positivity),
    (div_le_one (by positivity)).mpr ((r₂.trans r₁).trans (le_self_pow₀ u t.ne')),
    ?_,rfl,w,h₁.trans h,by rw [m]; exact r₁,?_,?_⟩
  · rw [mul_right_comm,m,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  · rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact (h₂.trans h).trans (by linarith [Real.add_one_le_exp L])
  exact (mul_le_mul_of_nonneg_right h₃ (pow_nonneg cp a)).trans_eq
    (by rw [v,mul_div_cancel₀ _ (zero_lt_one.trans_le g).ne'])

#print axioms multiplier
#print axioms room_bound
#print axioms choose_bias
end Bounds766.Rank
