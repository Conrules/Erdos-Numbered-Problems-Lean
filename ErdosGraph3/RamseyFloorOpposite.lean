import ErdosGraph3.RamseyFloorInterior

/-!
# Forcing opposite colours at the two size thresholds

In the remaining case of a two-leaf side and a non-caterpillar
on the other side, keep just one leaf from the pair. This enables
the blue construction with a leading singleton.
-/

noncomputable section
namespace Bounds562.Step.Low
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

lemma blue_core (h : Broad t) (a : 9 ≤ m) (l : m+2 ≤ mass t) :
    Hit false m t := by
  obtain ⟨p,q,i,j,rfl⟩ := h
  rw [mass] at l
  by_cases x : mass p = 2
  · by_cases b : 0 < gap q
    · obtain ⟨u,d,v,f⟩ := decompose b
      have w := blue_trunk v f.left (by omega) (by omega : 6 ≤ m)
        (by rw [mass,mass]; omega)
      exact w.up (.both (singleton p) (.refl _))
    have w := (pair (by omega : 6 ≤ m) i (by omega : m-2 ≤ mass q)).1
    rwa [decide_eq_false b] at w
  by_cases y : mass q = 2
  · by_cases b : 0 < gap p
    · obtain ⟨u,d,v,f⟩ := decompose b
      have w := blue_trunk v f.right (by omega) (by omega : 6 ≤ m)
        (by rw [mass,mass]; omega)
      exact w.up (.both (.refl _) (singleton q))
    have w := (pair (by omega : 6 ≤ m) j (by omega : m-2 ≤ mass p)).2
    rwa [decide_eq_false b] at w
  exact room a (by omega) (by omega) l _

theorem blue (a : 9 ≤ m) (l : m+2 ≤ mass t) (g : 0 < gap t) : Hit false m t := by
  obtain ⟨u,d,v,f⟩ := decompose g
  have := f.size
  by_cases i : 0 < d
  · exact blue_trunk v f i (by omega) (by omega)
  exact (blue_core v a (by omega)).up f.minor

theorem red (a : 9 ≤ m) (l : m+3 ≤ mass t)
    (b : m+4 ≤ mass t ∨ m%2 = 0) (g : 2 ≤ gap t) : Hit true m t := by
  obtain ⟨u,d,v,f⟩ := decompose (show 0 < gap t by omega)
  have := f.size
  rw [f.defect] at g
  by_cases i : m+2 ≤ mass u
  · exact (red_core v a i g).up f.minor
  exact red_trunk v f (by omega) a (by omega) g (by omega)

lemma incompatible (a : Hit (!z) (r+1) t) : ¬Compatible (by_shape rule) r z t := by
  obtain ⟨u,i,j,h,p⟩ := a
  intro g
  have := p.symm.trans (forced g i j h)
  cases z <;> contradiction

#print axioms blue
#print axioms red
#print axioms incompatible
end Bounds562.Step.Low
