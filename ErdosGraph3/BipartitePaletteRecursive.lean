import ErdosGraph3.BipartitePaletteLimit

/-!
# Optimizing the second palette by recursion

Feed the asymptotically optimal arrays back into the finite
construction. For a field of size tr+1 the extra palette
needs at most (1/√t+ε)√r colours once r is large enough.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

open Bounds766.PrimeWindow Filter
open scoped Topology
variable {k n s q r p t : ℕ} {a b c d u v : ℝ}

open Moment (R forced ceiling)

lemma extra_window (h : 1 ≤ t) (e : 1/√(t:ℝ) < b) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧ 1/a^2 < t := by
  have v : 0 < (t:ℝ) := by exact_mod_cast h
  obtain ⟨a,p,q⟩ := exists_between e
  have r : 0 < a := (by positivity : 0 < 1/√(t:ℝ)).trans p
  rw [div_lt_iff₀ (by positivity)] at p
  have j := pow_lt_pow_left₀ p (by norm_num) (by decide : (2:ℕ) ≠ 0)
  rw [one_pow,mul_pow,sq_sqrt v.le,mul_comm] at j
  exact ⟨a,r,q,(div_lt_iff₀ (by positivity)).mpr j⟩

theorem small (h : 1 ≤ t) (e : 1/√(t:ℝ) < b) :
    ∀ᶠ r : ℕ in atTop, ∃ s : ℕ, (s:ℝ) ≤ b*√(r:ℝ) ∧ Admits r s t := by
  obtain ⟨a,p,q,w⟩ := extra_window h e
  obtain ⟨N,l⟩ := eventually_atTop.1 (arrays h w)
  have v : Tendsto (fun r : ℕ => a*√(r:ℝ)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop p
  filter_upwards [v.eventually_ge_atTop N,primes_sqrt (q := 1) (b := 1)
    (by decide) (by decide) p q] with r i u
  obtain ⟨s,_,_,f,g⟩ := u
  have l₁ : (N:ℝ) < s := i.trans_lt f
  obtain ⟨n,j,k⟩ := l s (by exact_mod_cast l₁.le)
  have z := pow_le_pow_left₀ (by positivity) f.le 2
  rw [mul_pow,sq_sqrt (by positivity)] at z
  have y : (r:ℝ) ≤ 1/a^2 * (s:ℝ)^2 := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact z
  have m : r < n+1 := by exact_mod_cast y.trans_lt k
  exact ⟨s,g.le,j.shrink (by omega) le_rfl le_rfl⟩

theorem recursive (h : 1 ≤ t) (e : 1/√(t:ℝ) < b) :
    ∀ᶠ r : ℕ in atTop, IsPrimePow (t*r+1) →
      ∃ s : ℕ, (s:ℝ) ≤ b*√(r:ℝ) ∧ r*(t*r+2) < R (r+s) 2 (t+1) := by
  filter_upwards [small h e,eventually_ge_atTop 1] with r u i
  intro pr
  obtain ⟨s,j,g⟩ := u
  exact ⟨s,j,(grow pr h g).lower (forced (by omega) (by decide) (by omega))⟩

#print axioms extra_window
#print axioms small
#print axioms recursive
end Bounds558.Palette
