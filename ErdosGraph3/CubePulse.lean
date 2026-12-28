import ErdosGraph3.CubeGateGraph

/-!
# Counting a threshold by cancellation along one extra bit

Reflect the outgoing coordinates first. The signed decision is
now an alternating sequence with two successive positive terms
across the threshold. Pairing along any extra coordinate leaves
just the probability of one layer on n-2 coordinates.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {i j : V} {B : Finset V}

def pulse (m t : ℕ) : ℝ := if (t % 2 = m % 2 ↔ m ≤ t) then 1 else -1

theorem pulse_step (m t : ℕ) :
    pulse m t + pulse m (t+1) = 2 * ind (t+1 = m) := by
  unfold pulse ind
  split_ifs <;> norm_num
  all_goals exfalso; omega

theorem pulse_toggle (ne : j ≠ i) (x : Finset V) (m : ℕ) :
    pulse m (x.erase i).card + pulse m ((toggle j x).erase i).card =
      2 * ind (((x.erase i).erase j).card + 1 = m) := by
  rw [erase_toggle ne]
  by_cases h : j ∈ x.erase i
  · rw [toggle,if_pos h,add_comm]
    have a := pulse_step m ((x.erase i).erase j).card
    rwa [card_erase_add_one h] at a ⊢
  · rw [toggle,if_neg h,card_insert_of_notMem h,erase_eq_of_notMem h,pulse_step]

theorem erase_reflect (u : i ∉ B) (x : Finset V) :
    (flips B x).erase i = flips B (x.erase i) := by
  ext j
  by_cases e : j = i
  · subst j
    simp [flips,u]
  · simp [flips,e]

variable [Fintype V]

namespace Tournament
variable (T : Tournament V)

theorem sign_pulse (i : V) (x : Finset V) :
    sign (T.optimal i (flips (T.out i) x)) = pulse (T.target i) (x.erase i).card := by
  have r : reflect (T.out i) i (flips (T.out i) x) = x.erase i := by
    rw [reflect,erase_reflect (T.off i),flips_twice]
  simp only [sign,optimal_iff,threshold,reflect_parity (T.target_mod i),r,pulse]

theorem bias_layer (ne : j ≠ i) :
    bias T.optimal i =
      (uniform V).E (fun x => ind (((x.erase i).erase j).card+1 = T.target i)) := by
  have t := mean_equiv (Function.Involutive.toPerm _ (flips_twice (T.out i)))
    (fun x => sign (T.optimal i x))
  change (uniform V).E (fun x => sign (T.optimal i (flips (T.out i) x))) = bias _ i at t
  simp only [sign_pulse] at t
  have y := (uniform V).congr (fun x => pulse_toggle ne x (T.target i))
  rw [(uniform V).add,mean_toggle j (fun x => pulse (T.target i) (x.erase i).card),t,
    (uniform V).left] at y
  linarith only [y]

end Tournament

#print axioms pulse_step
#print axioms Tournament.bias_layer
end Bounds86
