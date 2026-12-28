import ErdosGraph3.CubeWeight
import ErdosGraph3.CubeDefect

/-!
# Mean error of deleting terms with too many free bits

A discrepancy requires at least one omitted term whose signed
pattern occurs. The resulting union bound uses the exact probability
of every pattern, even if different terms are dependent.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Formula
variable {V : Type*} [LinearOrder V] {J : Finset V} {i : V} (T : Formula V)

def omitted (d : ℕ) (J : Finset V) (p : Finset V × Finset V) (x : Finset V) :=
  d < (p.1 ∩ J).card ∧ agrees p.1 p.2 x

theorem agree_trim (d : ℕ) (x : Finset V)
    (h : ¬∃ p ∈ T.terms i, omitted d J p x) :
    T.rule i x = (T.trim d J).rule i x := by
  unfold rule
  dsimp only [trim]
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases t : (p.1 ∩ J).card ≤ d
  · rw [if_pos t]
  · have n : ¬ agrees p.1 p.2 x := fun g => h ⟨p,hp,lt_of_not_ge t,g⟩
    rw [if_neg t,conjunction,if_neg n]

theorem trim_point (d : ℕ) (J : Finset V) (f : Rules V) (i : V) (x : Finset V) :
    ind ((f + T.rule) i x ≠ (f + (T.trim d J).rule) i x) ≤
      ∑ p ∈ T.terms i, ind (omitted d J p x) := by
  have nn (p : Finset V × Finset V) (_ : p ∈ T.terms i) := ind_nn (omitted d J p x)
  by_cases t : ∃ p ∈ T.terms i, omitted d J p x
  · obtain ⟨p,hp,u⟩ := t
    exact (ind_le _).trans ((show (1 : ℝ) = ind (omitted d J p x) by simp [ind,u]).trans_le
      (single_le_sum nn hp))
  · simp only [Pi.add_apply,T.agree_trim d x t,ne_eq,not_true_eq_false]
    rw [show ind False = 0 by simp [ind]]
    exact sum_nonneg nn

variable [Fintype V]

theorem omit_cost (hi : i ∈ J) (p : Finset V × Finset V) (d : ℕ) :
    (uniform V).E (fun x => ind (omitted d J p x)) ≤ weight (d+1) i p.1 J := by
  by_cases h : d < (p.1 ∩ J).card
  · simp only [omitted,h,true_and,pattern_mass]
    exact weight_ge hi h
  · simp only [omitted,h,false_and,show ind False = 0 by simp [ind],(uniform V).const]
    exact weight_nn _ _ _ _

theorem trim_cost (d : ℕ) (J : Finset V) (f : Rules V) :
    (∑ i ∈ J, err (f + T.rule) (f + (T.trim d J).rule) i) ≤ T.load (d+1) J := by
  refine (sum_le_sum (fun i _ => (uniform V).mono (T.trim_point d J f i))).trans ?_
  have e (i : V) (hi : i ∈ J) :
      (uniform V).E (fun x => ∑ p ∈ T.terms i, ind (omitted d J p x)) ≤
        ∑ p ∈ T.terms i, weight (d+1) i p.1 J := by
    rw [mean_sum (T.terms i) (fun p x => ind (omitted d J p x))]
    exact sum_le_sum fun p _ => omit_cost hi p d
  refine (sum_le_sum e).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ J)
    fun i _ _ => sum_nonneg (fun p _ => weight_nn _ _ _ _)

end Formula

#print axioms Formula.agree_trim
#print axioms Formula.trim_cost
end Bounds86
