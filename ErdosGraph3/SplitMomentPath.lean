import ErdosGraph3.SplitMomentRecursion

/-!
# A path formulation for the mass hypotheses

Each Boolean string specifies a sequence of independent
duplications. At length j the number of copies of the
original edge kernel is exactly two to the power j.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

variable {S : Type} [Fintype S] {w : S → ℝ}
  {M L E δ θ : ℝ}

namespace Net

variable {N : Net S}

def copy (N : Net S) : List Bool → Net S
  | [] => N
  | true :: u => copy N.cols u
  | false :: u => copy N.rows u

def paths (N : Net S) (w : S → ℝ) (δ θ : ℝ) (n : ℕ) :=
  ∀ u : List Bool, u.length < n →
    (N.copy u).mass w ≤ exp (2^u.length * δ + (12/5)^u.length * θ/20)

theorem tests_of_paths {n : ℕ} (h : N.paths w δ θ n) : Tests w n N δ θ := by
  induction n generalizing N δ θ with
  | zero => exact True.intro
  | succ n ih =>
    rw [Tests]
    refine ⟨?_,ih ?_,ih ?_⟩
    · simpa only [List.length_nil,copy,pow_zero,one_mul] using h [] (by simp)
    · intro u k
      have f := h (true :: u) (by simp [k])
      rw [List.length_cons,copy,pow_succ,pow_succ] at f
      simpa only [mul_assoc] using f
    intro u k
    have f := h (false :: u) (by simp [k])
    rw [List.length_cons,copy,pow_succ,pow_succ] at f
    simpa only [mul_assoc] using f

theorem four (j : ℕ) : (2:ℝ)^j ≤ ((6/5)^j)^4 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem reach (h : 0 < θ) (l : 0 ≤ L) :
    ∃ n : ℕ, 7*L ≤ (6/5)^n*θ ∧ (2:ℝ)^n ≤ (1+14*L/θ)^4 := by
  obtain ⟨j,a,b⟩ : ∃ j : ℕ, 7*L/θ ≤ 2^j ∧ (2:ℝ)^j ≤ 1+14*L/θ := by
    have z : ∃ j : ℕ, 7*L/θ ≤ (2:ℝ)^j :=
      (pow_unbounded_of_one_lt (7*L/θ) (by norm_num : (1:ℝ) < 2)).imp fun _ t => t.le
    refine ⟨Nat.find z,Nat.find_spec z,?_⟩
    cases e : Nat.find z with
    | zero => simp only [pow_zero]; exact le_add_of_nonneg_right (by positivity)
    | succ i =>
      have f := lt_of_not_ge (Nat.find_min z (show i < Nat.find z by omega))
      rw [pow_succ]
      linarith only [f,show 14*L/θ = 2*(7*L/θ) by ring]
  refine ⟨4*j,(div_le_iff₀ h).mp (a.trans ?_),?_⟩
  · rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) b _

end Net

#print axioms Net.tests_of_paths
#print axioms Net.reach
end Bounds562.Cubic
