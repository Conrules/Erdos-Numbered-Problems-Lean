import ErdosGraph3.LocalFlagGeometry
import ErdosGraph3.LocalFlagTuran
import ErdosGraph3.EvenScaleGoal

/-!
# Upper bounds for H at prime-power scales

Take the complement of the ordered flag graph. A Turán
inequality supplies the local condition. Consecutive powers
of two give overlapping ranges of attainable orders.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

def capacityN (d a : ℕ) := 2^(a*d)*(a*d+1)^3

theorem finite (h : Fits p q d) (l : 1 ≤ d) (w : 2 ≤ a)
    (u : n ≤ capacityN d a) :
    H p q n < 4096*2^a*(a*d+1)^4 := by
  have z := (isPrimePow_nat_iff _).mpr
    ⟨2,a,Nat.prime_two,show 0 < a by omega,rfl⟩
  obtain ⟨F,f,i,b⟩ := Bounds572.field_of_size z
  have t : Fintype.card F ^ d = 2^(a*d) := by rw [b,pow_mul]
  obtain ⟨G,g,v⟩ := over_field F (show 4 ≤ Fintype.card F by
    rw [b];exact Nat.pow_le_pow_right (by decide : 0 < 2) w) l t.le
    (n := n) (by rw [t];exact u)
  have r : LocallyDense p q Gᶜ := by
    intro A m
    rw [← card_edges]
    exact dense h g (subset_univ _) m
  have y := H_upper r v
  rw [b,length] at y
  have : 0 < 4096*2^a*(a*d+1)^4 := by positivity
  omega

theorem bracket (l : 1 ≤ d) (s : capacityN d 1 < n) :
    ∃ a : ℕ, 1 ≤ a ∧ capacityN d a < n ∧ n ≤ capacityN d (a+1) := by
  have f : ∃ a : ℕ, n ≤ capacityN d a := by
    refine ⟨n,(Nat.lt_two_pow_self (n := n)).le.trans ?_⟩
    exact (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right n l)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have e : n ≤ capacityN d (Nat.find f) := Nat.find_spec f
  have i : 1 < Nat.find f := by
    by_contra! g
    exact s.not_ge (e.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d g))
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right d g) _) _)))
  refine ⟨Nat.find f - 1,by omega,lt_of_not_ge (Nat.find_min f (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find f)]

#print axioms finite
#print axioms bracket
end Bounds667.Flags
