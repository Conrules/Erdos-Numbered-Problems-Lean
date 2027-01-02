import ErdosGraph3.BipartiteCubicRecursion
import ErdosGraph3.BipartitePaletteFit

/-!
# Fitting projective covers to all large colour counts

A prime slightly below k supplies the projective classes.
An auxiliary square array needs only a vanishing share of k.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Bounds766.PrimeWindow Filter
open scoped Topology
variable {k n s q r p t : ℕ} {a b c d u v : ℝ}

open Moment (R forced ceiling)

lemma third_window (h : c < 1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ c < a^3 := by
  have z : Tendsto (fun y : ℝ => y^3) (𝓝[<] 1) (𝓝 (1:ℝ)) := by
    have g : Continuous (fun y : ℝ => y^3) := by fun_prop
    have d : Tendsto (fun y : ℝ => y^3) (𝓝[<] 1) (𝓝 ((1:ℝ)^3)) := g.continuousWithinAt
    simpa only [one_pow] using d
  have u : ∀ᶠ y in 𝓝[<] (1:ℝ), (0:ℝ) < y :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  obtain ⟨a,l,m,j⟩ := (u.and (eventually_mem_nhdsWithin.and
    (z.eventually (lt_mem_nhds h)))).exists
  obtain ⟨b,s,r⟩ := exists_between (show a < 1 from m)
  exact ⟨a,b,l,s,r,j⟩

theorem fit (u : 0 < a) (v : a < b) (z : b < 1) :
    ∀ᶠ k : ℕ in atTop, ∃ r : ℕ, a*k < (r:ℝ) ∧ Admits (r^3) k := by
  obtain ⟨d,f,j⟩ := exists_between v
  have w : Tendsto (fun k : ℕ => (d-a)*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr f)
  filter_upwards [Palette.field_window le_rfl (u.trans f) j,Palette.reserve z,
    w.eventually_ge_atTop 1] with k l g e
  obtain ⟨r,p,i,y⟩ := l
  obtain ⟨s,t,m,o⟩ := g
  norm_num at i p
  change 1 ≤ (d-a)*k at e
  have h : r+s ≤ k := by
    exact_mod_cast (show (r:ℝ)+s ≤ k by linarith only [y,o])
  have q := grow p.isPrimePow (seed t.isPrimePow (n:=r) (by omega))
  refine ⟨r,by linarith only [i,e],q.shrink ?_ h⟩
  nlinarith [sq_nonneg r]

theorem arrays (h : c < 1) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, Admits n k ∧ c*(k:ℝ)^3 < n := by
  obtain ⟨a,b,u,v,z,f⟩ := third_window h
  filter_upwards [fit u v z] with k l
  obtain ⟨r,i,j⟩ := l
  have p := pow_lt_pow_left₀ i (by positivity) (by decide : (3:ℕ) ≠ 0)
  rw [mul_pow] at p
  exact ⟨_,j,by rw [Nat.cast_pow];exact (mul_le_mul_of_nonneg_right f.le
    (by positivity : 0 ≤ (k:ℝ)^3)).trans_lt p⟩

#print axioms third_window
#print axioms fit
#print axioms arrays
end Bounds558.Cubic
