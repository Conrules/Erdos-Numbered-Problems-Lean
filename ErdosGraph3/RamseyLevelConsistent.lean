import ErdosGraph3.RamseyLevelOrder
import Mathlib.Data.List.Sort

/-!
# A level function from equality on increasing sequences

Assume only that two (r+1)-sets with the same strictly
increasing sequence of successive differences receive the
same colour. On one-direction caterpillars the level set
determines that sequence, hence also its colour.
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

def Consistent (g : Finset (Word n) → Bool) (r : ℕ) :=
  ∀ S T xs, #S = r+1 → #T = r+1 → Digits S xs → Digits T xs →
    xs.Pairwise (· < ·) → g S = g T

lemma Consistent.reads (h : Consistent g r) : ∃ c, Reads g c r := by
  let c (D : Finset (Fin n)) := decide
    (∃ S, Form S (back r) ∧ levels S = D ∧ g S = true)
  refine ⟨c,?_⟩
  intro S a
  apply Bool.eq_iff_iff.mpr
  unfold c
  rw [decide_eq_true_eq]
  refine ⟨fun e => ⟨S,a,rfl,e⟩,?_⟩
  rintro ⟨T,b,m,v⟩
  obtain ⟨xs,x,u⟩ := ascending a
  obtain ⟨ys,y,w⟩ := ascending b
  have e : xs = ys := u.eq_of_mem_iff w fun i => by rw [x.coords,y.coords,m]
  subst ys
  exact (h _ _ _ (a.size.trans (back_size _).1) (b.size.trans (back_size _).1)
    x y u).trans v

theorem unavoidable (p : 3 ≤ r) (q : r < k) (h : Consistent g r)
    (a : ∀ b, Avoid g (r+1) (k+1) b) (x : AboveIndex j D)
    (m : Ramsey r (k-1) k ≤ #D) (w : Word n) (b : Bool) :
    ∃ S, #S = r+1 ∧ LastLeast j S ∧ g S = b ∧ Frozen S w (insert j D) := by
  obtain ⟨_,e⟩ := h.reads
  obtain ⟨S,z,o,l,y⟩ := local_pair p q e a x m w b
  exact ⟨S,z,o.order,l,y⟩

#print axioms Consistent.reads
#print axioms unavoidable
end Bounds562.Step.Pattern
