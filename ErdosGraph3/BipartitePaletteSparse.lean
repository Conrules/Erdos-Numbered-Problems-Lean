import ErdosGraph3.BipartitePalettePair

/-!
# The two palettes

The primary colours have at most t common columns by a
root count. In each remaining colour, common columns have
the same projective point and the smaller array applies.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

variable {V W I J : Type} {F : Type} [Field F] {q r t k s p m n N : ℕ}
  {x y : V} {C : V → V → I}

open Bounds766.Powers Polynomial
variable {u : Labels F r t}

variable {v w z b : Point F r} {i : Fin r} {j : Fin s}
  {P : Fin r → Fin r → Fin s}

theorem main_sparse (a : 0 < t) (ne : v ≠ w) (i : Fin r) (f : Fin (t+1) → Point F r)
    (inj : Function.Injective f) (l : ∀ j, Main u i v (f j)) (h : ∀ j, Main u i w (f j)) :
    False := by
  let z := (u.val v.1 / u.val w.1)^t
  let g : Fin (t+1) → ↥(nthRootsFinset t z) := fun j =>
    ⟨ratio v w (f j),(mem_nthRootsFinset a _).mpr ((l j).root (h j))⟩
  have b : Function.Injective g := fun j k e =>
    inj (Main.unique a ne (l j) (h j) (l k) (h k) (congrArg Subtype.val e))
  have c := Fintype.card_le_of_injective _ b
  rw [Fintype.card_fin,Fintype.card_coe] at c
  exact Nat.not_succ_le_self _ (c.trans (root_bound _))

def Valid (u : Labels F r t) (P : Fin r → Fin r → Fin s) (v w : Point F r) :
    Fin r ⊕ Fin s → Prop
  | .inl i => Main u i v w
  | .inr j => pairing v.2 w.2 = 0 ∧ P v.1 w.1 = j

theorem extra_sparse (g : Good P t) (ne : v ≠ w) (j : Fin s) (f : Fin (t+1) → Point F r)
    (inj : Function.Injective f) (l : ∀ h, Valid u P v (f h) (.inr j))
    (r' : ∀ h, Valid u P w (f h) (.inr j)) : False := by
  have e := orthogonal (l 0).1 (r' 0).1
  have b : v.1 ≠ w.1 := fun z => ne (Prod.ext z e)
  apply g.sparse b j (fun h => (f h).1) _ (fun h => (l h).2) (fun h => (r' h).2)
  intro a b p
  apply inj
  refine Prod.ext p (orthogonal (z := v.2) ?_ ?_)
  · rw [flip]; exact (l a).1
  rw [flip]; exact (l b).1

#print axioms main_sparse
#print axioms extra_sparse
end Bounds558.Palette
