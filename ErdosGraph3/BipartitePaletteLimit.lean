import ErdosGraph3.BipartitePaletteFit
import ErdosGraph3.BipartiteMomentNumber

/-!
# The leading coefficient for every fixed second part

We prove the classical leading term for the complete graph
Ramsey number in Erdős 558, with the first part of size two.
For the original asymptotic result see Axenovich, Füredi and
Mubayi, J. Combinatorial Theory B 79 (2000), 66–86.
The intermediate result on arrays includes diagonal entries.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

open Bounds766.PrimeWindow Filter
open scoped Topology
variable {k n s q r p t : ℕ} {a b c d u v : ℝ}

open Moment (R forced ceiling)

lemma rescale (h : 1 ≤ t) (u : 0 < a) (w : c < t*a^2)
    (l : t*a*k < (t:ℝ)*r+1) :
    c*(k:ℝ)^2 < (r:ℝ)*(t*r+2)+1 := by
  have b : 1 ≤ (t:ℝ) := by exact_mod_cast h
  have g := pow_lt_pow_left₀ l (by positivity) (by decide : (2:ℕ) ≠ 0)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (t:ℝ) by positivity)
  linarith only [g,b,mul_le_mul_of_nonneg_right w.le
    (show 0 ≤ (t:ℝ)*(k:ℝ)^2 by positivity)]

theorem arrays (h : 1 ≤ t) (w : c < t) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, Admits n k t ∧ c*(k:ℝ)^2 < n+1 := by
  obtain ⟨a,b,u,v,z,f⟩ := inside w
  filter_upwards [fit h u v z] with k g
  obtain ⟨r,e,l⟩ := g
  exact ⟨_,l,by push_cast; exact rescale h u f e⟩

theorem lower (h : 1 ≤ t) (w : c < t) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℝ)^2 < R k 2 (t+1) := by
  filter_upwards [arrays h w,eventually_ge_atTop 1] with k b j
  obtain ⟨n,f,l⟩ := b
  have d : n+1 ≤ R k 2 (t+1) := f.lower (forced j (by decide) (by omega))
  exact l.trans_le (by exact_mod_cast d)

theorem limit (h : 1 ≤ t) :
    Tendsto (fun k : ℕ => (R k 2 (t+1):ℝ)/(k:ℝ)^2) atTop (𝓝 (t:ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro c w
    filter_upwards [lower h w,eventually_gt_atTop 0] with k f j
    exact (lt_div_iff₀ (by positivity)).mpr f
  intro c w
  have y : Tendsto (fun k : ℕ => (c-t)*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr w)
  filter_upwards [y.eventually_gt_atTop 1,eventually_ge_atTop 3,eventually_gt_atTop t]
    with k i a e
  have d : (R k 2 (t+1):ℝ) ≤ (t:ℝ)*k^2+k := by exact_mod_cast ceiling (upper_all a h e)
  have z : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  change 1 < (c-t)*k at i
  rw [div_lt_iff₀ (by positivity)]
  linarith only [d,mul_lt_mul_of_pos_right i z]

#print axioms rescale
#print axioms arrays
#print axioms lower
#print axioms limit
end Bounds558.Palette
