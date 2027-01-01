import ErdosGraph3.TriangleChoicesAvoid

/-!
# A triangle-free spanning subgraph with bounded independence number

One graph satisfies the resulting bound for every independent
set. The first version uses the exact recurrence, the second
has an explicit factor linear in the number of bits b.
-/

noncomputable section
namespace Bounds667.Choices
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds159.Weight (Book)

open Bounds159.Weight (f positive unit shifted excess_eq)
variable [Fintype V]

theorem thinning (h : Book G univ (d+1)) (p : 1 ≤ d) (a : 1 ≤ b)
    (l : Fintype.card V < 2^b) (g : Limited Gᶜ univ k) :
    ∃ (J : SimpleGraph V) (m : ℕ), J ≤ G ∧ Square.NoTri J ∧ Limited Jᶜ univ m ∧
      m * f (d+1) (bound d b) ≤ (k:ℝ) := by
  let x := f (d+1) (bound d b)
  have z : 0 < x := positive _ _
  let m := ⌊(k:ℝ)/x⌋₊
  have t : (k:ℝ) < ↑(m+1:ℕ) * x := by
    rw [← div_lt_iff₀ z,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  obtain ⟨J,i,j,r⟩ := avoid h p a l g t
  exact ⟨J,m,i,j,limited_iff.mpr r,(le_div_iff₀ z).mp
    (Nat.floor_le (show (0:ℝ) ≤ k / x by positivity))⟩

theorem thinning_explicit (h : Book G univ (d+1)) (p : 1 ≤ d) (a : 1 ≤ b)
    (l : Fintype.card V < 2^b) (g : Limited Gᶜ univ k) :
    ∃ J : SimpleGraph V, J ≤ G ∧ Square.NoTri J ∧
      Limited Jᶜ univ ((bound d b + 1)*k) := by
  obtain ⟨J,m,i,j,v,w⟩ := thinning h p a l g
  have u := mul_le_mul_of_nonneg_left (unit (d+1) (bound d b)) (Nat.cast_nonneg (α := ℝ) m)
  have t := mul_le_mul_of_nonneg_left w (show 0 ≤ (bound d b:ℝ)+1 by positivity)
  have e : (m:ℝ) ≤ (bound d b+1:ℝ)*k := by linarith only [u,t]
  have e' : m ≤ (bound d b+1)*k := by exact_mod_cast e
  exact ⟨J,i,j,fun _ s c => (v s c).trans e'⟩
#print axioms thinning
#print axioms thinning_explicit
end Bounds667.Choices
