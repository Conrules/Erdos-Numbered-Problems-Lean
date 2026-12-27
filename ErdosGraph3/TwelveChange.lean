import ErdosGraph3.TwelveBoard

/-!
# Normalizing a specified corner

Simultaneously permute the point names and rename the colours.
Two different point names may be sent to 11 and 0, respectively.
An incorrect colour at such a corner can then be reduced to
one of 11, 1 and 2, with 11 fixed by every relabelling.
-/

namespace Bounds811.Twelve

structure Change where
  p : I ≃ I
  t : I ≃ I
  law : ∀ i j, L (p i) (p j) = t (L i j)

noncomputable section
namespace Change

def ofMaps (u v : I → I) (hu : Function.Injective u) (hv : Function.Injective v)
    (h : ∀ i j, L (u i) (u j) = v (L i j)) : Change :=
  ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hu),
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hv),h⟩

def flip (A : Change) : Change where
  p := A.p.symm
  t := A.t.symm
  law i j := by
    apply A.t.injective
    rw [← A.law]
    simp

def followed (A B : Change) : Change where
  p := A.p.trans B.p
  t := A.t.trans B.t
  law i j := by simp [B.law,A.law]

theorem fix (A : Change) : A.t 11 = 11 := by
  simpa only [diag] using (A.law 0 0).symm

private def sub (k i : I) : I :=
  if i = 11 then 11 else ⟨(i.val+11-k.val)%11, by omega⟩

private def translate (k : I) : Change :=
  ofMaps (sub k) (sub k)
    (by unfold Function.Injective; revert k; decide +kernel)
    (by unfold Function.Injective; revert k; decide +kernel)
    (by revert k; decide +kernel)

private def invert : Change :=
  ofMaps ![11,10,5,7,8,2,9,3,4,6,1,0] ![0,9,6,3,5,4,2,8,7,1,10,11]
    (by unfold Function.Injective; decide +kernel)
    (by unfold Function.Injective; decide +kernel)
    (by decide +kernel)

private def move (k : I) : Change :=
  if k = 11 then translate 11 else (translate k).followed invert

private theorem move_self (k : I) : (move k).p k = 11 := by
  revert k
  decide +kernel

private def scale (c i : I) : I :=
  if i = 11 then 11 else
    let x : ℕ := ![1,1,1,4,3,9,4,5,3,5,9,1] c
    ⟨(i.val*x)%11, by omega⟩

private def resize (c : I) : Change :=
  ofMaps (scale c) (scale c)
    (by unfold Function.Injective; revert c; decide +kernel)
    (by unfold Function.Injective; revert c; decide +kernel)
    (by revert c; decide +kernel)

theorem normalize {a b c : I} (h : a ≠ b) (hc : c ≠ L a b) :
    ∃ A : Change, A.p a = 11 ∧ A.p b = 0 ∧ (A.t c = 11 ∨ A.t c = 1 ∨ A.t c = 2) := by
  let B := move a
  have hb : B.p b ≠ 11 := fun e => h (B.p.injective ((move_self a).trans e.symm))
  let D := B.followed (translate (B.p b))
  have ha : D.p a = 11 := by
    change sub (B.p b) (B.p a) = 11
    rw [show B.p a = 11 from move_self a]
    simp [sub]
  have he : D.p b = 0 := by
    change sub (B.p b) (B.p b) = 0
    exact (show ∀ i : I, i ≠ 11 → sub i i = 0 by decide +kernel) _ hb
  have hh : D.t c ≠ 0 := by
    intro e
    apply hc
    apply D.t.injective
    rw [e,← D.law,ha,he]
    rfl
  refine ⟨D.followed (resize (D.t c)),?_,?_,?_⟩
  · change scale (D.t c) (D.p a) = 11
    rw [ha]
    exact (show ∀ i : I, scale i 11 = 11 by decide +kernel) _
  · change scale (D.t c) (D.p b) = 0
    rw [he]
    exact (show ∀ i : I, scale i 0 = 0 by decide +kernel) _
  · exact (show ∀ i : I, i ≠ 0 → scale i i = 11 ∨ scale i i = 1 ∨ scale i i = 2
      by decide +kernel) _ hh

end Change
end
#print axioms Change.normalize
end Bounds811.Twelve
