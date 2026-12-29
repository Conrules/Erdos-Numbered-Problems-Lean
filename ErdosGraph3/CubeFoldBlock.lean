import ErdosGraph3.CubeFoldProduct

/-!
# A perfectly covered block as a two-state operator

Let C be an independent subset with exactly one neighbor
in C for each point outside C. On the indicator of C and
its signed derivative the adjacency has off-diagonal
coefficients 1 and p, where p is the length of the block.
This is the Hamming construction underlying Wang's Lemma 3.2.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Fold

open Bounds86.Weights Bounds86.Signing

variable {w v : List ℕ} {m n p q : ℕ}

theorem op_square (w : List ℕ) (f : Word → ℤ) (x : Word) :
    op w (op w f) x = energy w * f x := by
  induction w generalizing f x with
  | nil => simp
  | cons a w ih =>
    obtain ⟨b,x,rfl⟩ := decompose x
    simp only [op_push,op_add,op_scale,ih,energy_cons,Bool.not_not,Nat.cast_add,Nat.cast_pow]
    cases b <;> norm_num [unit] <;> ring

theorem energy_one (n : ℕ) : energy (List.replicate n 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,energy_cons,ih]; omega

def Perfect (p : ℕ) (C : Word → Bool) :=
  (∀ x, C x = true → ∀ i : Fin p, C (flip i x) = false) ∧
  ∀ x, C x = false → ∃! i : Fin p, C (flip i x) = true

def rare (C : Word → Bool) : Word → ℤ := fun x => if C x then 1 else 0
def usual (p : ℕ) (C : Word → Bool) := op (List.replicate p 1) (rare C)

theorem usual_step (p : ℕ) (C : Word → Bool) (x : Word) :
    op (List.replicate p 1) (usual p C) x = p*rare C x := by
  rw [usual,op_square,energy_one]

variable {C : Word → Bool}

theorem Perfect.zero (c : Perfect p C) {x : Word} (h : C x = true) : usual p C x = 0 := by
  rw [usual,axes]
  exact sum_eq_zero fun i _ => by simp [rare,c.1 x h i]

theorem Perfect.sign (c : Perfect p C) {x : Word} (h : C x = false) : IsSign (usual p C x) := by
  obtain ⟨i,a,t⟩ := c.2 x h
  rw [usual,axes,sum_eq_single_of_mem i (mem_univ _)]
  · simpa [rare,a] using signs i x
  intro j _ e
  have z : C (flip j x) ≠ true := fun k => e (t _ k)
  simp [rare,z]

def mark (p : ℕ) (C : Word → Bool) (x : Word) := usual p C x + rare C x

theorem Perfect.mark_sign (c : Perfect p C) (x : Word) : IsSign (mark p C x) := by
  cases h : C x
  · simpa [mark,rare,h] using c.sign h
  simp [mark,rare,h,c.zero h,IsSign]

end Fold

#print axioms Fold.op_square
#print axioms Fold.usual_step
#print axioms Fold.Perfect.sign
#print axioms Fold.Perfect.mark_sign
end Bounds86
