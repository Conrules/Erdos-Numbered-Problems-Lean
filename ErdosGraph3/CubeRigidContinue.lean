import ErdosGraph3.CubeRigidCover

/-!
# Uniqueness of continuation from one vertex and its neighbors

On moving in a present direction i the incoming set of i does
not change, while the old absent set becomes the outgoing set
of i. This determines every neighbor at the new vertex. A step
in an absent direction is handled by commuting it with a present
step. Thus the radius-one data determine the entire rule.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rigid

variable {n d : ℕ} {f g : Rules (Fin n)} {i j k : Fin n} {x : Finset (Fin n)}

structure Agree (f g : Rules (Fin n)) (x : Finset (Fin n)) : Prop where
  center : lost f x = lost g x
  near : ∀ i, out f x i = out g x i

theorem same_live (t : lost f x = lost g x) : live f x = live g x := by
  ext i
  have w : i ∈ lost f x ↔ i ∈ lost g x := by rw [t]
  simpa only [← inactive,not_iff_not] using w

theorem Agree.same_back (t : Agree f g x) (i : Fin n) : back f x i = back g x i := by
  rw [back,back,same_live t.center,funext t.near]

variable (h : PackedLaw d f) (r : PackedLaw d g)
include h r

theorem from_one (a : i ∈ live f x) (t : lost f x = lost g x)
    (u : out f x i = out g x i) (v : back f x i = back g x i) : Agree f g x := by
  have b := (same_live t) ▸ a
  have w : third f x i = third g x i := by rw [third,third,same_live t,u,v]
  refine ⟨t,?_⟩
  intro j
  by_cases z : j ∈ live f x
  · by_cases e : j ∈ out f x i
    · rw [h.follow a e,r.follow b (u ▸ e),v]
    by_cases l : j ∈ back f x i
    · rw [h.precede a l,r.precede b (v ▸ l),w]
    have k : j ∈ third f x i := mem_rest.mpr ⟨z,e,l⟩
    rw [h.parallel a k,r.parallel b (w ▸ k),u]
  have z' := inactive.mp z
  rw [h.toLaw.frozen z',r.toLaw.frozen (t ▸ z'),t]

theorem move_live (e : Agree f g x) (a : i ∈ live f x) : Agree f g (toggle i x) := by
  refine from_one h r (h.toLaw.next_live a) (e.near i) ?_ ?_
  · rw [out,out,toggle_twice,e.center]
  rw [h.toLaw.back_same a,r.toLaw.back_same (same_live e.center ▸ a),e.same_back]

theorem move (e : Agree f g x) (i : Fin n) : Agree f g (toggle i x) := by
  by_cases a : i ∈ live f x
  · exact move_live h r e a
  have u : lost f (toggle i x) = lost f x := h.toLaw.frozen (inactive.mp a)
  have w : lost f (toggle i x) = lost g (toggle i x) := e.near i
  refine ⟨w,?_⟩
  intro j
  by_cases v : j ∈ live f x
  · rw [out,out,toggle_comm j i]
    exact (move_live h r e v).near i
  have t : j ∈ lost f (toggle i x) := by rw [u]; exact inactive.mp v
  rw [h.toLaw.frozen t,r.toLaw.frozen (w ▸ t),w]

theorem determine (a : Agree f g ∅) : f = g := by
  have e (x : Finset (Fin n)) : Agree f g x := by
    induction x using Finset.induction_on with
    | empty => exact a
    | @insert i x ni ih =>
      rw [← show toggle i x = insert i x from if_neg ni]
      exact move h r ih i
  funext i x
  have u : f i x = 1 ↔ g i x = 1 := by
    rw [← mem_live,← mem_live,same_live (e x).center]
  exact (show ∀ p q : ZMod 2, (p = 1 ↔ q = 1) → p = q by decide) _ _ u

end Rigid

#print axioms Rigid.from_one
#print axioms Rigid.move_live
#print axioms Rigid.move
#print axioms Rigid.determine
end Bounds86
