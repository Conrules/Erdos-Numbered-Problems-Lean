import ErdosGraph3.RadoTests
import ErdosGraph3.RadoChain

/-!
# Soundness of the finite table

First certify the first excluded order. Any larger counterexample
would restrict to that order. Then certify the deficit bounds at
every smaller order, using evenness to test the next possible value.
Every step uses only earlier rows.
-/

noncomputable section
namespace Bounds112.Finite
open Finset
open scoped Classical

def one (D : Board) (k u : ℕ) : Bool :=
  let H := D.bound (k+1) u
  decide (2*(k+1)*u ≤ H) ||
    test D k u (D.weight (k+1) u) 1048576 (2*(H/2+1))

def row (D : Board) (k : ℕ) : Bool :=
  prices D k && test D k (D.width (k+1)+1) 1 0 0 &&
    allLess (D.width (k+1)+1) (one D k)

variable {D : Board} {k : ℕ}

theorem Earlier.start (D : Board) : Earlier D 0 := by
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  intro V G s h
  have := h.order
  unfold deficit
  constructor <;> omega

theorem row_sound (prior : Earlier D k) (pass : row D k = true) : Row D (k+1) := by
  intro V G s h
  rw [row,Bool.and_eq_true,Bool.and_eq_true] at pass
  obtain ⟨⟨prices,top⟩,rest⟩ := pass
  have b : #s ≤ D.width (k+1) := by
    by_contra! lt
    obtain ⟨t,sub,ht⟩ := exists_subset_card_eq (show D.width (k+1)+1 ≤ #s from lt)
    have v : Limited G (k+1) t := ⟨h.free,fun u hu => h.cap u (hu.trans sub)⟩
    rw [← ht] at top
    exact test_sound prior prices v (by omega) (Nat.zero_le _) top
  refine ⟨b,?_⟩
  have r := less_sound rest (Nat.lt_succ_of_le b)
  dsimp only [one] at r
  rw [Bool.or_eq_true,decide_eq_true_eq] at r
  rcases r with easy|t
  · exact (Nat.sub_le _ _).trans easy
  by_contra! big
  have pos : 0 < #s := by
    by_contra! z
    unfold deficit at big
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at big
    omega
  have ev := deficit_even G (k+1) s
  obtain ⟨m,em⟩ := ev
  exact test_sound prior prices h pos (by omega) t

theorem Earlier.next (prior : Earlier D k) (pass : row D k = true) : Earlier D (k+1) := by
  intro j hj
  rcases hj.eq_or_lt with rfl|e
  · exact row_sound prior pass
  · exact prior j (Nat.le_of_lt_succ e)

theorem Earlier.upper (prior : Earlier D k) {j : ℕ} (hj : j ≤ k) :
    dirRamsey3 (j+1) ≤ D.width j + 1 :=
  Ceiling.ramsey (fun G s h => (prior j hj G s h).1)

#print axioms Earlier.next
#print axioms Earlier.upper
end Bounds112.Finite
