import ErdosGraph3.CubeLocal
import ErdosGraph3.CubeOrbitCross

/-!
# Selecting a side by a general invariant test

The choice at a missing bit is made on the lower word, so every
axis votes in the same way at its two endpoints. No restriction
on the test is needed beyond constancy on the orbit.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V}

namespace Block
variable (A : Block I) (p : Finset V → Prop)

def tally (x : Finset V) :=
  (∑ a ∈ A.lo, vote p a x) + ∑ a ∈ A.hi, vote (fun y => ¬p y) a x

theorem tally_bound (h : ∀ x y, Orbit A.axes x y → (p x ↔ p y))
    {s : ℕ} (hl : A.lo.card = s) (hr : A.hi.card = s) (x : Finset V) :
    |2 * (A.tally p x - s)| ≤ variation A.lo A.hi x := by
  obtain ⟨q,t⟩ := vote_common h x
  have l := vote_identity (B := A.lo) (fun a ha => t a (mem_union_left _ ha))
  have r := vote_identity (B := A.hi) (fun a ha => t a (mem_union_right _ ha))
  rw [hl] at l
  rw [hr] at r
  have e (a : V) : vote (fun y => ¬p y) a x = 1 - vote p a x := by
    by_cases c : p (x.erase a) <;> simp [vote,ind,c]
  have id : 2 * (A.tally p x - s) =
      (ind q - ind (p x)) * (totalSpin A.lo x - totalSpin A.hi x) := by
    simp only [tally,e,sum_sub_distrib,sum_const,nsmul_eq_mul,hr]
    linear_combination l - r
  rw [id,abs_mul,variation]
  apply mul_le_of_le_one_left (abs_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith [ind_nn q,ind_le q,ind_nn (p x),ind_le (p x)]

variable [Fintype V]

theorem tally_bias (h : ∀ x y, Orbit A.axes x y → (p x ↔ p y)) {f : Rules V}
    (hb : Blind I f) {N : ℕ} (hl : A.lo.card = N^2) (hr : A.hi.card = N^2) :
    (N : ℝ)^2 * bias f A.p ≤
      2 * (uniform V).E (fun x => A.tally p x * lower f A.p x) + 2 * N := by
  have e (x : Finset V) :
      2 * ((N^2 : ℕ) : ℝ) * lower f A.p x ≤
        2 * (A.tally p x * lower f A.p x) + variation A.lo A.hi x := by
    have b : 2 * (((N^2 : ℕ) : ℝ) - A.tally p x) * lower f A.p x ≤
        variation A.lo A.hi x := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) (lower_abs _ _ _)).trans
      rw [abs_mul,abs_sub_comm,← abs_mul]
      exact A.tally_bound p h hl hr x
    linarith only [b]
  have b := (uniform V).mono e
  rw [(uniform V).left,(uniform V).add,(uniform V).left,Nat.cast_pow] at b
  linear_combination b + variation_bound A.disj hl hr - (N : ℝ)^2 * lower_mean hb A.pin

end Block

#print axioms Block.tally_bias
end Bounds86
