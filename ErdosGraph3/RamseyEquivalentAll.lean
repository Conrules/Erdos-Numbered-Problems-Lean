import ErdosGraph3.RamseyEquivalentCompare

/-!
# Erdős 562 if and only if Erdős 564

Every individual fixed uniformity at least three, existence of
one such uniformity and the assertion for every such uniformity
are equivalent to the double exponential triple lower bound.
Failure can be tested on arbitrarily large exceptional targets.
These equivalences do not assume a uniform splitting assertion
or decide the common truth value of the two problems.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86 Filter Real Topology Asymptotics
open scoped Classical

variable {i j k m n r : ℕ} {x y a b d : ℝ}
  {f g : ℕ → ℕ}

theorem fixed_iff (p : 3 ≤ r) :
    ((fun k => log^[r-1] (R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) ↔
    (∃ c > (0:ℝ), ∀ᶠ k : ℕ in atTop, (2:ℝ)^(2:ℝ)^(c*k) ≤ R 3 k) :=
  (theta_iff p).trans ⟨necessary p,sufficient p⟩

theorem all_iff :
    (∀ r ≥ 3, (fun k => log^[r-1] (R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) ↔
    (∃ c > (0:ℝ), ∀ᶠ k : ℕ in atTop, (2:ℝ)^(2:ℝ)^(c*k) ≤ R 3 k) :=
  ⟨fun h => (fixed_iff le_rfl).mp (h 3 le_rfl),fun h _ p => (fixed_iff p).mpr h⟩

theorem one_iff_all :
    (∃ r ≥ 3, (fun k => log^[r-1] (R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) ↔
    (∀ r ≥ 3, (fun k => log^[r-1] (R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) :=
  any_iff.trans all_iff.symm

theorem exceptional (p : 3 ≤ r) :
    (¬ ((fun k => log^[r-1] (R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ)))) ↔
    ∀ c > (0:ℝ), ∀ N : ℕ, ∃ k ≥ N, L 3 k < c*k := by
  rw [fixed_iff p]
  change (¬Double) ↔ _
  rw [double_iff_slope]
  simp only [Slope,eventually_atTop]
  push Not
  rfl

#print axioms fixed_iff
#print axioms all_iff
#print axioms one_iff_all
#print axioms exceptional
end Bounds562.Rado
