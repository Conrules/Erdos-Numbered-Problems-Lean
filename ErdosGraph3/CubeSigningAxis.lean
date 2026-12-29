import ErdosGraph3.CubeWeightsFamily

/-!
# Decomposing the unweighted operator by direction

The canonical sign in direction i is the product of the signs
of all preceding bits. We express the operator with n unit
weights as a sum of n terms on the initial segment.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Signing

open Bounds86.Weights Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {x : Finset (Fin n)} {f : Word → ℤ}
  {g : Rules (Fin n)} {H : Graph n}

def flip (i : ℕ) (x : Word) : Word := fun j => if j = i then !x j else x j

def phase (i : ℕ) (x : Word) := ∏ j ∈ range i, unit (x j)

theorem flip_zero (b : Bool) (x : Word) : flip 0 (push b x) = push (!b) x := by
  funext j
  cases j <;> rfl

theorem flip_next (b : Bool) (i : ℕ) (x : Word) :
    flip (i+1) (push b x) = push b (flip i x) := by
  funext j
  cases j with
  | zero => rfl
  | succ j => simp only [flip,push,Nat.succ.injEq]

theorem phase_next (b : Bool) (i : ℕ) (x : Word) :
    phase (i+1) (push b x) = unit b * phase i x := by
  unfold phase
  rw [prod_range_succ',mul_comm]
  rfl

theorem signs (i : ℕ) (x : Word) : IsSign (phase i x) := by
  induction i with
  | zero => simp [phase,IsSign]
  | succ i ih =>
    rw [phase,prod_range_succ]
    exact ih.mul (unit_sign _)

theorem phase_flip (i j : ℕ) (x : Word) :
    phase i (flip j x) = (if j < i then -1 else 1) * phase i x := by
  induction i with
  | zero => simp [phase]
  | succ i ih =>
    have t (y : Word) : phase (i+1) y = phase i y * unit (y i) := prod_range_succ _ _
    rw [t,t,ih]
    rcases lt_trichotomy j i with h|h|h
    · rw [if_pos h,if_pos (by omega : j < i+1),show flip j x i = x i from if_neg h.ne']
      ring
    · subst j
      have k : unit (flip i x i) = -unit (x i) := by
        simp only [flip,if_true]
        cases x i <;> decide
      rw [k,if_neg (lt_irrefl _),if_pos (Nat.lt_succ_self _)]
      ring
    rw [if_neg h.not_gt,if_neg (by omega : ¬ j < i+1),show flip j x i = x i from if_neg h.ne]
    ring

theorem axes (n : ℕ) (f : Word → ℤ) (x : Word) :
    op (List.replicate n 1) f x = ∑ i : Fin n, phase i x * f (flip i x) := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    obtain ⟨b,y,rfl⟩ := decompose x
    rw [List.replicate_succ,op_push,ih,Fin.sum_univ_succ,mul_sum]
    have u : phase 0 (push b y) = 1 := by simp [phase]
    simp only [u,flip_zero,Fin.val_zero,Fin.val_succ,phase_next,flip_next,mul_assoc,Nat.cast_one,one_mul]

end Signing

#print axioms Signing.flip_next
#print axioms Signing.phase_flip
#print axioms Signing.axes
end Bounds86
