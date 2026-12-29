import ErdosGraph3.CubeSigningAxis

/-!
# Switching preserves the square sign

Each vertex sign occurs twice on a square, and the prefix
sign changes in just one of the two directions. Thus the
product of all four edge signs is negative.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Signing

open Bounds86.Weights Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {x : Finset (Fin n)} {f : Word → ℤ}
  {g : Rules (Fin n)} {H : Graph n}

theorem involution (i : ℕ) (x : Word) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem commute (i j : ℕ) (x : Word) : flip j (flip i x) = flip i (flip j x) := by
  funext k
  simp only [flip]
  split_ifs <;> rfl

def spin (f : Word → ℤ) (i : ℕ) (x : Word) := phase i x * f x * f (flip i x)

theorem spin_sign (p : ∀ x, IsSign (f x)) (i : ℕ) (x : Word) : IsSign (spin f i x) :=
  ((signs i x).mul (p x)).mul (p _)

theorem spin_axis (f : Word → ℤ) (i : ℕ) (x : Word) :
    spin f i (flip i x) = spin f i x := by
  rw [spin,phase_flip,involution,if_neg (lt_irrefl _),spin]
  ring

theorem spin_face (p : ∀ x, IsSign (f x)) {i j : ℕ} (h : i ≠ j) (x : Word) :
    spin f i x * spin f i (flip j x) * spin f j x * spin f j (flip i x) = -1 := by
  simp only [spin,phase_flip,commute i j x]
  have a : (if j < i then (-1:ℤ) else 1) * (if i < j then (-1:ℤ) else 1) = -1 := by
    rcases h.lt_or_gt with t|t <;> simp [t,t.not_gt]
  calc
    _ = ((if j < i then (-1:ℤ) else 1) * (if i < j then (-1:ℤ) else 1)) *
        (phase i x*phase i x) * (phase j x*phase j x) * (f x*f x) *
        (f (flip i x)*f (flip i x)) * (f (flip j x)*f (flip j x)) *
        (f (flip i (flip j x))*f (flip i (flip j x))) := by ring
    _ = -1 := by simp only [a,(signs _ _).self,(p _).self,mul_one]

theorem spin_sum (n : ℕ) (f : Word → ℤ) (x : Word) :
    ∑ i : Fin n, spin f i x = f x * op (List.replicate n 1) f x := by
  rw [axes,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [spin]; ring

end Signing

#print axioms Signing.spin_axis
#print axioms Signing.spin_face
#print axioms Signing.spin_sum
end Bounds86
