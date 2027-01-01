import ErdosGraph3.RamseyObstructionEmbed

/-!
# How the two certificates become necessary

Suppose an avoiding input has a monochromatic set of size k−1
in colour b. If the prescribed rule succeeds at target k+d
in that colour, every host of gap at least d must contain a
non-caterpillar minor forcing the other colour.
-/

noncomputable section
namespace Bounds562.Step.Barrier
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

variable {d e h L : ℕ} {F : Shape → Option Bool}
  {c : Finset (Fin n) → Bool}

variable {D E : Finset (Fin n)} {S T : Finset (Word n)}

theorem lift_mono (g : Form S t) (h : levels S ⊆ D) (a : MonoOn r c D b)
    (e : Compatible (by_shape f) r b t) : MonoOn (r+1) (route (by_shape f) c) S b := by
  intro U i j
  have ne := card_pos.mp (show 0 < #U by omega)
  obtain ⟨p,v⟩ := formed ne
  have u := subset_minor g i ne
  rw [v.model_eq] at u
  rw [route,v.model_eq,by_shape]
  split
  · rename_i w
    have o := v.count (no_gap.mp w)
    exact a _ ((levels_sub i).trans h) (by omega)
  rename_i y
  exact forced e u (v.size.symm.trans j) (Nat.pos_of_ne_zero y)

theorem needed (w : #D+1 = k) (a : MonoOn r c D b)
    (v : Avoid (route (by_shape f) c) (r+1) (k+d) b) :
    Cert (by_shape f) r (k+d) d b := by
  intro t j x y
  have m : span t ≤ #D+1 := by
    have := (bounds t).2
    unfold gap at x
    omega
  obtain ⟨S,g,z⟩ := realize t m
  exact v S (g.size.trans j) (lift_mono g z a y)

#print axioms lift_mono
#print axioms needed
end Bounds562.Step.Barrier
