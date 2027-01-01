import ErdosGraph3.RamseyLevelPack

/-!
# A barrier to a two-colour step with two unit increments

Suppose the strictly increasing sequences use only their
coordinates, and a sequence with order type (2,3,…,r,1)
uses only its smallest coordinate. All other edges are free.
The dimension of a successful cube is at most R_r(k−1,k).
At the extremal dimension R_r(k)−1 every such colouring fails.

This is a restriction on possible solutions to Section 9,
Question 1 of arXiv:2612.00040. It leaves the general step and
the growth questions in Erdős 562 and 564 open.
-/

noncomputable section
namespace Bounds562.Step.Pattern
open Finset Bounds86 Bounds564.Cube Shape Barrier
open scoped Classical

variable {n k m r d : ℕ} {i j : Fin n} {x y w : Word n}
  {A B S T U V : Finset (Word n)} {D E J : Finset (Fin n)}
  {p q t u v : Shape} {b : Bool}
  {g : Finset (Word n) → Bool} {c : Finset (Fin n) → Bool}

variable {xs ys : List (Fin n)}

def UniformLast (g : Finset (Word n) → Bool) (r : ℕ) :=
  ∀ j, ∃ b, ∀ S, #S = r+1 → LastLeast j S → g S = b

theorem ceiling (p : 3 ≤ r) (q : r < k) (h : Consistent g r) (t : UniformLast g r)
    (a : ∀ b, Avoid g (r+1) (k+1) b) : n ≤ Ramsey r (k-1) k := by
  by_contra! v
  let j : Fin n := ⟨0,by omega⟩
  obtain ⟨b,w⟩ := t j
  obtain ⟨F,l,_⟩ := pack p q h a j (by dsimp [j]; omega) (!b)
  obtain ⟨i,y,z⟩ := l (fun _ => false)
  have e := z.symm.trans (w _ i y)
  cases b <;> contradiction

theorem obstruction (p : 3 ≤ r) (q : r < k) :
    ∃ n, n+1 = R r k ∧ Off (Fin n) r k k ∧
      ∀ g : Finset (Word n) → Bool, Consistent g r → UniformLast g r →
        ∃ S, #S = k+1 ∧ ∃ b, MonoOn (r+1) g S b := by
  have s := size_le r k
  have t := Two.double p q
  refine ⟨R r k-1,by omega,off_diag.mpr (by omega),?_⟩
  intro g h w
  by_contra! f
  have y := ceiling p q h w (fun b S e => f S e b)
  omega

#print axioms ceiling
#print axioms obstruction
end Bounds562.Step.Pattern
