import ErdosGraph3.TwelveStages

/-!
# Explicit parameters for the density argument

For reciprocal density m put k = floor(d/F)+1. We only test
subsets of size at least m*k. Here F is cubic in m, so this
subset threshold scales as d/m².
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {d m : ℕ}

def factor (m : ℕ) :=
  max (110*(1+3*m)) (max (110*(m+2*m^2)) (3*(m+m^2+2*m^3)))

def unitSize (m d : ℕ) := d/factor m + 1

def testSize (m d : ℕ) := m*unitSize m d

theorem factor_lower (m : ℕ) : 110 ≤ factor m :=
  le_trans (by omega : 110 ≤ 110*(1+3*m)) (le_max_left _ _)

theorem unit_bounds (m d : ℕ) :
    d ≤ factor m * unitSize m d ∧ factor m * unitSize m d ≤ d+factor m := by
  have hp : 0 < factor m := lt_of_lt_of_le (by decide) (factor_lower _)
  rw [unitSize,mul_comm]
  constructor
  · exact ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le
  rw [add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem scale (hm : 0 < m) (hd : 10*factor m ≤ d) :
    let k := unitSize m d
    let t := testSize m d
    let q := (d+99)/100
    Steps m t q k ∧ 2*(12+48*(q-1)) < d ∧
      2*stage m t (stage m t (stage m t k)) ≤ d := by
  let k := unitSize m d
  let t := testSize m d
  let q := (d+99)/100
  have hk : 0 < k := Nat.succ_pos _
  have hg : 10*(factor m*k) ≤ 11*d := by
    have : factor m*k ≤ d+factor m := (unit_bounds m d).2
    omega
  have h₀ : 110*(1+3*m) ≤ factor m := le_max_left _ _
  have h₁ : 110*(m+2*m^2) ≤ factor m := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 3*(m+m^2+2*m^3) ≤ factor m := (le_max_right _ _).trans (le_max_right _ _)
  have hq : d ≤ 100*q := by unfold q; omega
  have hw : k+3*t ≤ q := by
    change k+3*(m*k) ≤ q
    linarith only [hg,hq,Nat.mul_le_mul_right k h₀]
  have hu : stage m t (stage m t k) ≤ q := by
    change m*k+m*(m*k+m*k) ≤ q
    linarith only [hg,hq,Nat.mul_le_mul_right k h₁]
  refine ⟨⟨Nat.mul_pos hm hk,le_rfl,hw,hu⟩,?_,?_⟩
  · have := factor_lower m
    omega
  change 2*(m*k+m*(m*k+m*(m*k+m*k))) ≤ d
  linarith only [hg,Nat.mul_le_mul_right k h₂,Nat.zero_le d]

#print axioms unit_bounds
#print axioms scale
end Bounds811.Twelve
