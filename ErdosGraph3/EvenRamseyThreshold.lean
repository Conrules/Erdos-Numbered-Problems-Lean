import ErdosGraph3.EvenRamseyAlternating
import ErdosGraph3.EvenRamseyEdges

/-!
# Existence of the numerical threshold

Each colour class also avoids a complete bipartite graph.
Its previously proved subquadratic upper bound ensures
finiteness, so the infimum is attained.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

open Bounds714 Filter Real
variable [NeZero d]

theorem Admits.estimate (h : Admits d n k) :
    (n:ℝ)^2 - n ≤ 2*(k:ℝ)*(exPair n d:ℝ) := by
  have q := h.edges.trans (Nat.mul_le_mul_left _ square_bound)
  have w : (n.choose 2 : ℝ) ≤ k*(exPair n d:ℝ) := by exact_mod_cast q
  rw [Nat.cast_choose_two] at w
  linarith only [w]

lemma obstruction (p : 2 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Admits d n k → (n:ℝ)^(1/(d:ℝ)) ≤ 4*k := by
  filter_upwards [upper p (by norm_num : (1:ℝ)/2 < 1),eventually_ge_atTop (2 : ℕ)] with n i u
  intro k h
  have v : (2:ℝ) ≤ n := by exact_mod_cast u
  have z : (0:ℝ) < n := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^((2:ℝ)-1/d))
  rw [← Real.rpow_add z,sub_add_cancel,Real.rpow_two]
  linarith only [h.estimate,mul_le_mul_of_nonneg_left i (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right v z.le]

theorem exists_forced (p : 2 ≤ d) (k : ℕ) : ∃ n, Forces d n k := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)^(1/(d:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0:ℝ) < 1/d)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,a,b⟩ := ((obstruction p).and (t.eventually (eventually_gt_atTop (4*(k:ℝ))))).exists
  exact ⟨n,Classical.byContradiction fun h => b.not_ge (a k (not_forces.mp h))⟩

def ramsey (d k : ℕ) [NeZero d] := sInf {n : ℕ | Forces d n k}

theorem least (p : 2 ≤ d) (k : ℕ) :
    IsLeast {n : ℕ | Forces d n k} (ramsey d k) :=
  ⟨Nat.sInf_mem (show Set.Nonempty {n : ℕ | Forces d n k} from exists_forced p k),
    fun _ i => Nat.sInf_le i⟩

#print axioms Admits.estimate
#print axioms obstruction
#print axioms exists_forced
#print axioms least
end Bounds555
