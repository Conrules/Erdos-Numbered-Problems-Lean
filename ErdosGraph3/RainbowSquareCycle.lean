import ErdosGraph3.RainbowSquareBase
import Mathlib.Algebra.Ring.Fin

/-!
# Encoding repeated incidences by triples

In each non-singleton monochromatic star, permute the
leaves without fixed points. This records every incidence
of a repeated colour at its centre exactly once.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {V K : Type*} {G : SimpleGraph V} {c : V → V → K}
  {a b d x y z w : V} {i j : K} {n : ℕ}

lemma shift_exists (A : Finset V) :
    ∃ g : A → A, Function.Injective g ∧ (1 < #A → ∀ a, g a ≠ a) := by
  by_cases t : 1 < #A
  · let e := Fintype.equivFin A
    have h : 1 < Fintype.card A := by simpa using t
    let _ : NeZero (Fintype.card A) := ⟨by omega⟩
    let u : Fin (Fintype.card A) := ⟨1,h⟩
    have p : u ≠ 0 := fun d => one_ne_zero (congrArg Fin.val d)
    refine ⟨fun a => e.symm (e a + u),fun a b w => ?_,fun _ a w => ?_⟩
    · exact e.injective (add_right_cancel (e.symm.injective w))
    have q := e.symm.injective (w.trans (e.symm_apply_apply a).symm)
    exact p (add_left_cancel (q.trans (add_zero (e a)).symm))
  exact ⟨id,Function.injective_id,fun h => (t h).elim⟩

def turn (A : Finset V) := (shift_exists A).choose

variable [Fintype V]

def star (G : SimpleGraph V) (c : V → V → K) (x : V) (i : K) :=
  univ.filter fun y => G.Adj x y ∧ c x y = i

@[simp] lemma mem_star :
    y ∈ star G c x i ↔ G.Adj x y ∧ c x y = i := by simp [star]

def next (G : SimpleGraph V) (c : V → V → K) (x y : V) : V :=
  if h : G.Adj x y then
    (turn (star G c x (c x y)) ⟨y,mem_star.mpr ⟨h,rfl⟩⟩).val else y

lemma next_eq (p : G.Adj x y) (e : c x y = i) :
    next G c x y = (turn (star G c x i) ⟨y,mem_star.mpr ⟨p,e⟩⟩).val := by
  subst i
  rw [next,dif_pos p]

lemma same (p : G.Adj x y) (c : V → V → K) :
    G.Adj x (next G c x y) ∧ c x (next G c x y) = c x y := by
  rw [next_eq p rfl]
  exact mem_star.mp (Subtype.property _)

lemma next_inj (p : G.Adj x y) (q : G.Adj x z) (e : next G c x y = next G c x z) :
    y = z := by
  have r := ((same p c).2.symm.trans (congrArg (c x) e)).trans (same q c).2
  rw [next_eq p r,next_eq q rfl] at e
  exact congrArg Subtype.val ((shift_exists _).choose_spec.1 (Subtype.ext e))

lemma next_ne (p : G.Adj x y) (t : 1 < #(star G c x (c x y))) :
    next G c x y ≠ y := by
  rw [next_eq p rfl]
  intro e
  exact (shift_exists _).choose_spec.2 t ⟨y,mem_star.mpr ⟨p,rfl⟩⟩ (Subtype.ext e)

#print axioms shift_exists
#print axioms same
#print axioms next_inj
#print axioms next_ne
end Bounds810
