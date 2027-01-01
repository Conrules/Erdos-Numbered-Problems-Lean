import ErdosGraph3.SplitTrialFloor

/-!
# A fixed number of levels on all large dyadic targets

Necessity produces examples at every sufficiently large
prefix length. For sufficiency one fixed length is enough
if the examples occur on the entire tail in j. The definition
of an example includes the avoiding triple colouring itself.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early
variable {s i j k n q C N t : ℕ}

open Filter Asymptotics

/-- A single fixed prefix length, throughout a tail of dyadic targets. -/
def Persistent (C : ℕ) :=
  ∃ s J : ℕ, ∀ j ≥ J, ∀ h : width C ≤ j, ExampleAt (configure (s := s) h)

theorem persistent_double (e : Persistent C) : Rado.Double := by
  obtain ⟨s,J,w⟩ := e
  refine ⟨((2:ℝ)^(s+1))⁻¹,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2^(J+width C+s) : ℕ)] with k p
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) p
  let j := Nat.log 2 k - s
  have y : j+s = Nat.log 2 k := by unfold j; omega
  have h : width C ≤ j := by omega
  have x : 2^(j+s) ≤ k := by
    rw [y]
    exact Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) p))
  have z : (k:ℝ) ≤ (2:ℝ)^(j+s+1) := by
    rw [y]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have d : ((2:ℝ)^(s+1))⁻¹ * k ≤ (2:ℝ)^j := by
    rw [inv_mul_le_iff₀ (by positivity),←pow_add,show s+1+j = j+s+1 by omega]
    exact z
  refine le_trans ?_ ((scale_lower h (w j (by omega) h)).le.trans
    (Nat.cast_le.mpr (target_mono x)))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) d)

theorem double_iff_persistent (C : ℕ) : Rado.Double ↔ Persistent C := by
  refine ⟨fun a => ?_,persistent_double⟩
  obtain ⟨S,q⟩ := from_double a C
  exact ⟨S,S,q S le_rfl⟩

theorem fixed_iff_persistent {r : ℕ} (p : 3 ≤ r) (C : ℕ) :
    ((fun k => log^[r-1] (Bounds562.R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) ↔ Persistent C :=
  (Rado.fixed_iff p).trans (double_iff_persistent C)

#print axioms persistent_double
#print axioms double_iff_persistent
#print axioms fixed_iff_persistent
end Bounds562.Trial
