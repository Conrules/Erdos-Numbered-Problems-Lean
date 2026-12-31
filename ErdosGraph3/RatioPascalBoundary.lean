import ErdosGraph3.RatioProductInverse
import ErdosGraph3.GapBlockAlong

/-!
# Pascal recursion with a product boundary

When st ≤ k², the corresponding Ramsey threshold is at most P(k).
Use Pascal's recursion between two such boundary points.
-/

noncomputable section
namespace Bounds627.Pascal
open Finset SimpleGraph Real Filter RamseyGaps Bounds627
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

lemma boundary (h : s*t ≤ k^2) : R (s+1) (t+1) ≤ P k := by
  by_contra! g
  have v := (raw g).trans h
  exact (Nat.lt_irrefl _) ((product_threshold _ _).mp v)

theorem recursion (s t : ℕ) :
    R (s+2) (t+2) ≤ R (s+1) (t+2) + R (s+2) (t+1) := by
  apply Forces.upper
  intro G g
  have i : 0 < R (s+1) (t+2) := positive s (t+1)
  let x : Fin (R (s+1) (t+2) + R (s+2) (t+1)) := ⟨0,by omega⟩
  obtain ⟨A,B,_,_,e,f,l⟩ := partition g (mem_univ x)
  rw [card_univ,Fintype.card_fin] at e
  have u : #A < R (s+1) (t+2) := f.small
  have v : #B < R (s+2) (t+1) := l.small
  omega

lemma base (a b : ℕ) (h : s*t ≤ k^2) :
    R (s+1) (t+1) ≤ (a+b).choose a * P k :=
  (boundary h).trans (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega)))
#print axioms boundary
#print axioms recursion
#print axioms base
end Bounds627.Pascal
