import ErdosGraph3.CubeFoldCover

/-!
# The distribution of selected states is reversible

The ordinary signed adjacency is symmetric for the counting
measure. Hence the operator on the compressed states is
symmetric for the distribution induced by the actual map.
No assumption about the sizes of the fibers is needed.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Fold

open Bounds86.Weights Bounds86.Signing

variable {w v : List ℕ} {m n p q : ℕ}

variable {α : Type} {A : Action α} {C : Word → Bool}

variable {β : Type} [Fintype β] {c : β → α}

def Reversible (c : β → α) (A : Action α) :=
  ∀ F G : α → ℤ, ∑ x, F (c x) * A G (c x) = ∑ x, A F (c x) * G (c x)

theorem axis_symm (i : Fin n) (f g : Word → ℤ) :
    ∑ x : Finset (Fin n), f (tailZero x) * (phase i (tailZero x) *
        g (Signing.flip i (tailZero x))) =
      ∑ x : Finset (Fin n), phase i (tailZero x)*f (Signing.flip i (tailZero x)) *
        g (tailZero x) := by
  let e := Function.Involutive.toPerm _ (toggle_twice i)
  rw [← Equiv.sum_comp e (fun x => f (tailZero x) * (phase i (tailZero x) *
    g (Signing.flip i (tailZero x))))]
  refine sum_congr rfl fun x _ => ?_
  change f (tailZero (toggle i x)) * (phase i (tailZero (toggle i x)) *
    g (Signing.flip i (tailZero (toggle i x)))) = _
  rw [bit_toggle,phase_flip,if_neg (lt_irrefl _),involution]
  ring

theorem op_symm (n : ℕ) (f g : Word → ℤ) :
    ∑ x : Finset (Fin n), f (tailZero x) * op (List.replicate n 1) g (tailZero x) =
    ∑ x : Finset (Fin n), op (List.replicate n 1) f (tailZero x) * g (tailZero x) := by
  simp only [axes,mul_sum,sum_mul]
  rw [sum_comm,sum_comm (s := (univ : Finset (Finset (Fin n))))]
  exact sum_congr rfl fun i _ => axis_symm i f g

theorem symmetry {s : Word → ℤ} {d : Word → α} (p : ∀ x, IsSign (s x))
    (e : ∀ F x, op (List.replicate n 1) (copy s d F) x = s x*A F (d x)) :
    Reversible (fun x : Finset (Fin n) => d (tailZero x)) A := by
  intro F G
  have h := op_symm n (copy s d F) (copy s d G)
  have u (i : Word) (a b : ℤ) : s i*a*(s i*b) = a*b := by
    rw [mul_mul_mul_comm,(p i).self,one_mul]
  simpa only [e,copy,u] using h

end Fold

#print axioms Fold.axis_symm
#print axioms Fold.op_symm
#print axioms Fold.symmetry
end Bounds86
