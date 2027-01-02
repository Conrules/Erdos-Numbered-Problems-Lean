import ErdosGraph3.BipartitePaletteRecursion
import ErdosGraph3.PrimeWindowIntervals

/-!
# Placing the main field inside the colour budget

Primes congruent to one modulo t let us leave any fixed
positive proportion of the colours for a smaller palette.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

open Bounds766.PrimeWindow Filter
open scoped Topology
variable {k n s q r p t : ℕ} {a b c d u v : ℝ}

lemma inside {x : ℝ} (w : c < x) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ c < x*a^2 := by
  have i : c < x*(1:ℝ)^2 := by simpa using w
  have g : Continuous (fun y : ℝ => x*y^2) := by fun_prop
  have z : Tendsto (fun y : ℝ => x*y^2) (𝓝[<] 1) (𝓝 (x*1^2)) := g.continuousWithinAt
  have u : ∀ᶠ y in 𝓝[<] (1:ℝ), (0:ℝ) < y :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  obtain ⟨a,l,m,j⟩ := (u.and (eventually_mem_nhdsWithin.and
    (z.eventually (lt_mem_nhds i)))).exists
  obtain ⟨b,s,r⟩ := exists_between (show a < 1 from m)
  exact ⟨a,b,l,s,r,j⟩

theorem field_window (h : 1 ≤ t) (u : 0 < a) (v : a < b) :
    ∀ᶠ k : ℕ in atTop, ∃ r : ℕ, (t*r+1).Prime ∧
      t*a*k < (t:ℝ)*r+1 ∧ (r:ℝ) < b*k := by
  have j : (0:ℝ) < t := by exact_mod_cast h
  have y := primes_in_interval h (b := 1) (by simp) (mul_pos j u)
    (mul_lt_mul_of_pos_left v j)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually y] with k l
  obtain ⟨p,pr,e,i,d⟩ := l
  obtain ⟨r,f⟩ := (Nat.modEq_iff_dvd' pr.pos).mp e.symm
  have w : p = t*r+1 := by have := pr.pos;omega
  rw [w] at pr i d
  push_cast at i d
  refine ⟨r,pr,i,lt_of_mul_lt_mul_left ?_ j.le⟩
  linarith only [d]

#print axioms inside
#print axioms field_window
end Bounds558.Palette
