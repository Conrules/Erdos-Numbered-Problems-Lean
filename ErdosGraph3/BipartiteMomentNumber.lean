import ErdosGraph3.BipartiteMomentSharp

/-!
# The full threshold function and explicit upper bounds

Use the exact labelling and copy predicates of Erdős 558.
The least order is attained for all positive parameters.
The function R is a threshold definition, not a general
closed-form solution.
-/

noncomputable section
namespace Bounds558.Moment
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {n k r t s a b m j p q d : ℕ}
  {f : Fin k → ℕ}

def R (k s t : ℕ) := sInf {n : ℕ | Forces k s t n}

theorem least (a : 1 ≤ k) (b : 1 ≤ s) (v : 1 ≤ t) :
    IsLeast {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k),
      ∃ i, completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i} (R k s t) := by
  have h : Set.Nonempty {n : ℕ | Forces k s t n} := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    exact ⟨_,first a s t⟩
  exact ⟨Nat.sInf_mem h,fun _ w => Nat.sInf_le w⟩

theorem forced (a : 1 ≤ k) (b : 1 ≤ s) (v : 1 ≤ t) : Forces k s t (R k s t) :=
  (least a b v).1

theorem ceiling (h : Forces k s t n) : R k s t ≤ n :=
  Nat.sInf_le (s := {n : ℕ | Forces k s t n}) h

theorem bound (a : 2 ≤ k) (b : 3 ≤ s) (t : ℕ) :
    R k s (t+1) ≤ t*k^s+(k-1)*s.choose 2+s :=
  ceiling (sharper a b t)

theorem pair (a : 1 ≤ k) (t : ℕ) : R k 2 (t+1) ≤ t*k^2+k+2 := by
  have h := ceiling (first a 1 t)
  rw [show loss k 1 = k by unfold loss;norm_num;omega] at h
  exact h

theorem triple (a : 2 ≤ k) (t : ℕ) : R k 3 (t+1) ≤ t*k^3+3*k := by
  refine (bound a (by decide : 3 ≤ 3) t).trans ?_
  rw [show (3:ℕ).choose 2 = 3 by decide]
  omega

theorem four (a : 2 ≤ k) (t : ℕ) : R k 4 (t+1) + 2 ≤ t*k^4+6*k := by
  have h := bound a (by decide : 3 ≤ 4) t
  rw [show (4:ℕ).choose 2 = 6 by decide] at h
  omega

#print axioms least
#print axioms forced
#print axioms ceiling
#print axioms bound
#print axioms pair
#print axioms triple
#print axioms four
end Bounds558.Moment
