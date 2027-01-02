import ErdosGraph3.BipartiteStarCover
import Mathlib.Data.ZMod.Basic

/-!
# Grouping a proper edge colouring into equal blocks

Any proper edge colouring with kt colours can be grouped
into k colours with degree at most t. Sum labels always
give this on the cyclic group of order kt.
-/

noncomputable section
namespace Bounds558.Star
open Finset SimpleGraph Real
open scoped Classical

open Moment (R forced ceiling)
variable {V I : Type} {n k s m t u d : ℕ}
  {C : Fin k → V → V → Prop}

/-- Each colour occurs at most once at a given vertex. -/
structure Proper (f : V → V → I) : Prop where
  symm : ∀ x y, f y x = f x y
  unique : ∀ x y z, x ≠ y → x ≠ z → f x y = f x z → y = z

variable [Fintype V] [Fintype I] {f : V → V → I}

theorem Proper.group (h : Proper f) (w : Fintype.card I = k*t) :
    ∃ C : Fin k → V → V → Prop, Cover C t := by
  let e := Fintype.equivOfCardEq (show Fintype.card I = Fintype.card (Fin k × Fin t) by
    simp [w])
  let C (i : Fin k) (x y : V) := (e (f x y)).1 = i
  refine ⟨C,fun i x y a => ?_,fun x y _ => ⟨_,rfl⟩,?_⟩
  · unfold C
    rwa [h.symm]
  intro i x
  let S := univ.filter fun y => x ≠ y ∧ C i x y
  refine ⟨S,?_,fun y a b => mem_filter.mpr ⟨mem_univ _,a,b⟩⟩
  let g : S → Fin t := fun y => (e (f x y.val)).2
  have b : Function.Injective g := by
    intro y z p
    obtain ⟨u,v⟩ := (mem_filter.mp y.property).2
    obtain ⟨r,s⟩ := (mem_filter.mp z.property).2
    exact Subtype.ext (h.unique _ _ _ u r (e.injective (Prod.ext (v.trans s.symm) p)))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective g b

theorem Proper.lower (h : Proper f) (w : Fintype.card I = k*t) (a : 1 ≤ k) :
    Fintype.card V < R k 1 (t+1) := by
  obtain ⟨_,g⟩ := h.group w
  exact g.lower a

theorem basic (a : 1 ≤ k) (b : 1 ≤ t) : k*t < R k 1 (t+1) := by
  let : NeZero (k*t) := ⟨by positivity⟩
  have g : Proper (fun x y : ZMod (k*t) => x+y) :=
    ⟨fun _ _ => add_comm _ _,fun _ _ _ _ _ e => add_left_cancel e⟩
  simpa only [ZMod.card] using g.lower (ZMod.card (k*t)) a

#print axioms Proper.group
#print axioms Proper.lower
#print axioms basic
end Bounds558.Star
