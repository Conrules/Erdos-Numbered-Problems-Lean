import ErdosGraph3.PrimeWindowBounds
import ErdosGraph3.PrimeWindowDecay

/-!
# Testing a positive simple pole against a translated frequency window

A positive residue makes the large-bandwidth test exceed
any fixed multiple of the two unit-bandwidth tests.
The same displacement d works for all three integrals.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

variable {T u x d η : ℝ}

variable {F f : ℝ → ℝ → ℂ} {c r : ℝ}

def Expansion (F f : ℝ → ℝ → ℂ) (r : ℝ) : Prop :=
  ∀ ⦃d⦄, 0 < d → ∀ t, F d t = f d t + (r:ℂ)*pole d t

lemma split (hf : Continuous (Function.uncurry f)) (he : Expansion F f r)
    (hd : 0 < d) (T x : ℝ) :
    B T x (F d) = B T x (f d) + r*B T x (pole d) := by
  rw [show F d = fun t => f d t + (r:ℂ)*pole d t from funext (he hd)]
  rw [B_add T x (g := fun t => (r:ℂ)*pole d t) (hf.uncurry_left d) (continuous_const.mul (pole_cont hd)),B_real_mul]

lemma large_test (hr : 0 < r) (hf : Continuous (Function.uncurry f))
    (he : Expansion F f r) (ht : 0 < T) :
    ∀ᶠ x in atTop, ∀ᶠ d in 𝓝[>] (0:ℝ), r*(T/8)-1 ≤ B T x (F d) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),boundary ht.le hf] with x hx k
  have a : ∀ᶠ d in 𝓝[>] (0:ℝ), 2*d < T :=
    ((show Continuous (fun d : ℝ => 2*d) by fun_prop).continuousAt.tendsto.eventually
      (gt_mem_nhds (by simpa : 2*(0:ℝ) < T))).filter_mono nhdsWithin_le_nhds
  have b : ∀ᶠ d in 𝓝[>] (0:ℝ), exp (d*x) < 2 :=
    ((show Continuous (fun d : ℝ => exp (d*x)) by fun_prop).continuousAt.tendsto.eventually
      (gt_mem_nhds (by simp : exp (0*x) < 2))).filter_mono nhdsWithin_le_nhds
  filter_upwards [a,b,k,eventually_mem_nhdsWithin] with d i j l hd
  change 0 < d at hd
  rw [split hf he hd]
  linarith only [(abs_lt.mp l).1,mul_le_mul_of_nonneg_left (pole_lower hd i.le hx j.le) hr.le]

lemma unit_test (hr : 0 < r) (hf : Continuous (Function.uncurry f)) (he : Expansion F f r) :
    ∀ᶠ x in atTop, ∀ᶠ d in 𝓝[>] (0:ℝ), B 1 x (F d) ≤ 1+r*(2*π) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),boundary zero_le_one hf] with x hx k
  filter_upwards [k,eventually_mem_nhdsWithin] with d i hd
  change 0 < d at hd
  rw [split hf he hd]
  exact add_le_add (abs_lt.mp i).2.le (mul_le_mul_of_nonneg_left (pole_upper hd hx) hr.le)

theorem detect (hr : 0 < r) (hf : Continuous (Function.uncurry f)) (he : Expansion F f r)
    (hc : 0 < c) :
    ∀ᶠ x in atTop, ∃ d T : ℝ, 0 < d ∧ 0 < T ∧
      c*(B 1 x (F d)+B 1 (x+π) (F d)) < B T x (F d) := by
  obtain ⟨T,b⟩ := exists_gt (8*(1+2*c*(1+r*(2*π)))/r)
  have ht : 0 < T := lt_trans (by positivity) b
  have shift : Tendsto (fun x : ℝ => x+π) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right pi_pos.le) tendsto_id
  have h := unit_test hr hf he
  filter_upwards [large_test hr hf he ht,h,shift.eventually h] with x a u v
  obtain ⟨d,i,j,k,hd⟩ := (a.and (u.and (v.and eventually_mem_nhdsWithin))).exists
  refine ⟨d,T,hd,ht,lt_of_lt_of_le ?_ i⟩
  linarith only [(div_lt_iff₀ hr).mp b,mul_le_mul_of_nonneg_left (add_le_add j k) hc.le]

#print axioms large_test
#print axioms unit_test
#print axioms detect
end Bounds766.PrimeWindow
