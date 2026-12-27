import ErdosGraph3.CubeBlocks
import ErdosGraph3.CubeMean
import Mathlib.Tactic.NormNum

/-!
# Measuring excess in one direction

Bias is twice the density of a direction minus one. For a rule
that ignores its own bit we can count on just the lower half of
the cube. This keeps the two pivot bits absent in the square
constructed from a pair of obstructions.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {f : Rules V}

def sign (z : ZMod 2) : ℝ := if z = 1 then 1 else -1

def lower (f : Rules V) (i : V) (x : Finset V) : ℝ :=
  if i ∈ x then 0 else sign (f i x)

theorem sign_le (z : ZMod 2) : sign z ≤ 1 := by unfold sign; split <;> norm_num

theorem lower_abs (f : Rules V) (i : V) (x : Finset V) : |lower f i x| ≤ 1 := by
  unfold lower sign
  split_ifs <;> simp

theorem lower_pair (h : Blind I f) {i : V} (hi : i ∈ I) (x : Finset V) :
    lower f i x + lower f i (toggle i x) = sign (f i x) := by
  by_cases u : i ∈ x
  · have e := h i hi (x.erase i)
    rw [insert_erase u] at e
    simp [lower,toggle,u,e]
  · simp [lower,toggle,u]

theorem lower_axis {i a : V} (hne : a ≠ i) (x : Finset V) (b : Prop)
    (r : i ∉ x.erase a → f i (x.erase a) = 1 → f i (insert a (x.erase a)) = 1 → b) :
    lower f i x + lower f i (toggle a x) ≤ 2 * ind b := by
  by_cases c : b
  · rw [ind,if_pos c]
    linarith [(le_abs_self _).trans (lower_abs f i x),
      (le_abs_self _).trans (lower_abs f i (toggle a x))]
  have e : lower f i x + lower f i (toggle a x) =
      lower f i (x.erase a) + lower f i (insert a (x.erase a)) := by
    by_cases u : a ∈ x
    · rw [toggle,if_pos u,insert_erase u,add_comm]
    · rw [toggle,if_neg u,erase_eq_of_notMem u]
  rw [e,ind,if_neg c]
  by_cases w : i ∈ x.erase a
  · simp [lower,w]
  · have t : i ∉ insert a (x.erase a) := by
      rw [mem_insert]
      exact not_or.mpr ⟨hne.symm,w⟩
    rw [lower,if_neg w,lower,if_neg t]
    by_cases v : f i (x.erase a) = 1
    · have u := mt (r w v) c
      simp [sign,v,u]
    · unfold sign
      rw [if_neg v]
      split <;> norm_num

variable [Fintype V]

def bias (f : Rules V) (i : V) : ℝ := (uniform V).E fun x => sign (f i x)

omit [LinearOrder V] in
theorem bias_le (f : Rules V) (i : V) : bias f i ≤ 1 :=
  (uniform V).le fun _ => sign_le _

theorem lower_mean (h : Blind I f) {i : V} (hi : i ∈ I) :
    2 * (uniform V).E (lower f i) = bias f i := by
  have b := (uniform V).congr (lower_pair h hi)
  rw [(uniform V).add,mean_toggle,← two_mul] at b
  exact b

#print axioms lower_axis
#print axioms lower_mean
end Bounds86
