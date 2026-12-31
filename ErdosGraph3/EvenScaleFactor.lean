import ErdosGraph3.PrimeWindowIntervals

/-!
# The coefficient from a power construction

Constructing b p^m edges on a p^k vertices for every prime p
will give every lower coefficient below b a^(−m/k).
-/

noncomputable section
namespace Bounds572
open Filter Real
open scoped Classical

open scoped Topology
variable {p q k m n a b : ℕ} {c x y : ℝ}

def factor (a b k m : ℕ) := (b:ℝ) * ((a:ℝ)⁻¹)^((m:ℝ)/k)

theorem factor_pos (u : 0 < a) (v : 0 < b) (k m : ℕ) : 0 < factor a b k m := by
  unfold factor
  positivity

def scale (a k : ℕ) := ((a:ℝ)⁻¹)^((k:ℝ)⁻¹)

lemma scale_pos (u : 0 < a) (k : ℕ) : 0 < scale a k := by
  unfold scale
  positivity

lemma scale_exact (a : ℕ) (u : 0 < k) : (scale a k)^k = (a:ℝ)⁻¹ :=
  rpow_inv_natCast_pow (by positivity) u.ne'

lemma scale_factor (a b k m : ℕ) : factor a b k m = b*(scale a k)^m := by
  rw [factor,scale,div_eq_mul_inv,mul_comm (m:ℝ),rpow_mul_natCast (by positivity)]

lemma ratio (u : 0 < a) (h : c < factor a b k m) :
    ∃ x : ℝ, 0 < x ∧ x < scale a k ∧ c < b*x^m := by
  rw [scale_factor] at h
  have g : Continuous (fun x : ℝ => (b:ℝ)*x^m) := by fun_prop
  have v : Tendsto (fun x : ℝ => (b:ℝ)*x^m) (𝓝[<] (scale a k))
      (𝓝 (b*(scale a k)^m)) := g.continuousWithinAt
  have t : ∀ᶠ x in 𝓝[<] (scale a k), (0:ℝ) < x :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (scale_pos u k))
  obtain ⟨x,e,i,j⟩ := (t.and (eventually_mem_nhdsWithin.and
    (v.eventually (lt_mem_nhds h)))).exists
  exact ⟨x,e,i,j⟩

#print axioms factor_pos
#print axioms scale_pos
#print axioms scale_exact
#print axioms scale_factor
#print axioms ratio
end Bounds572
