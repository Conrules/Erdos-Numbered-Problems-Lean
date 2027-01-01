import ErdosGraph3.RamseyFloorRule

/-!
# The two witnesses when singleton splits are available

A single leading singleton forces blue. When the core is too
small, its parity can be adjusted by trimming one leaf. For red
we choose the largest even core compatible with keeping at least
two leading singletons.
-/

noncomputable section
namespace Bounds562.Step.Low
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

lemma four (g : 0 < gap t) : 4 ≤ mass t := by
  obtain ⟨u,d,b,w⟩ := decompose g
  exact b.size.trans w.minor.le

lemma at_least_six (v : Broad t) (g : 2 ≤ gap t) : 6 ≤ mass t := by
  obtain ⟨p,q,i,j,rfl⟩ := v
  rw [gap_join] at g
  rw [mass]
  by_cases x : 0 < gap p
  · have := four x; omega
  by_cases y : 0 < gap q
  · have := four y; omega
  omega

lemma blue_trunk (v : Broad t) (f : Extend t d u)
    (a : 0 < d) (b : 6 ≤ m) (l : m+1 ≤ mass u) : Hit false m u := by
  have g := f.size
  by_cases y : m-1 ≤ mass t
  · obtain ⟨w,i,h,p⟩ := v.trimmed (by omega : 4 ≤ m-1) y
    exact Hit.tail f i h (by omega) (by omega) (by simp; omega)
  have k := v.size
  by_cases z : mass t = 4
  · have q : gap t < 2 := by
      by_contra! r
      have := at_least_six v r
      omega
    exact Hit.tail f (.refl t) v (by omega) (by omega) (by simp; omega)
  let j := mass t - (mass t+1)%2
  obtain ⟨w,i,h,p⟩ := v.trimmed (show 4 ≤ j by unfold j; omega)
    (show j ≤ mass t by unfold j; omega)
  unfold j at p
  exact Hit.tail f i h (by omega) (by omega) (by simp; omega)

lemma red_trunk (v : Broad t) (f : Extend t d u)
    (a : 2 ≤ d) (b : 9 ≤ m) (l : m+1 ≤ mass u) (g : 2 ≤ gap t)
    (q : 3 ≤ d ∨ m%2 = 0) : Hit true m u := by
  have := at_least_six v g
  have := f.size
  let z := min (mass t) (m-2)
  let j := z-z%2
  obtain ⟨w,i,h,p,y⟩ := v.retain g (show 6 ≤ j by unfold j z; omega)
    (show j ≤ mass t by unfold j z; omega)
  unfold j z at p
  exact Hit.tail f i h (by omega) (by omega) (by simp; omega)

#print axioms blue_trunk
#print axioms red_trunk
end Bounds562.Step.Low
