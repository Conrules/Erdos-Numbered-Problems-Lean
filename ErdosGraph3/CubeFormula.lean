import ErdosGraph3.CubeExpansion
import ErdosGraph3.CubeSlice

/-!
# Truncation by intersection with the free axes

A signed conjunction need not have low degree in the original
variables. After fixing the exterior bits, its degree is at most
the number of free bits in its support. The system of retained
terms may also be added to another collection of admissible rules.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {J : Finset V} {d : ℕ}
  {f g : Rules V}

theorem Fits.add (h : Fits d J f) (u : Fits d J g) : Fits d J (f + g) := by
  intro x
  obtain ⟨a,b,c⟩ := h x
  obtain ⟨r,s,t⟩ := u x
  refine ⟨a+r,?_,?_⟩
  · intro i hi v hv w hw e y hy ni nv nw l
    exact congrArg₂ (· + ·) (b i hi v hv w hw e y hy ni nv nw l)
      (s i hi v hv w hw e y hy ni nv nw l)
  · intro i hi
    funext y
    change pin J f x i y + pin J g x i y = _
    rw [c i hi,t i hi]
    simp only [eval,Pi.add_apply,sum_add_distrib]

theorem Fits.zero (d : ℕ) (J : Finset V) : Fits d J (0 : Rules V) := by
  intro x
  refine ⟨0,?_,?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl
  · intro i _
    funext y
    simp [eval,pin]

/-- A row is an XOR of equality tests on arbitrary masks.
Only the entries of the second component on the mask matter. -/
structure Formula (V : Type*) where
  terms : V → Finset (Finset V × Finset V)
  off : ∀ i, ∀ p ∈ terms i, i ∉ p.1

namespace Formula
variable (T : Formula V)

def size [Fintype V] := ∑ i, (T.terms i).card

def rule : Rules V := fun i x =>
  ∑ p ∈ T.terms i, conjunction p.1 p.2 x

def coeff : Rules V := fun i s =>
  ∑ p ∈ T.terms i, termCoeff p.1 p.2 s

def trim (d : ℕ) (J : Finset V) : Formula V where
  terms i := (T.terms i).filter fun p => (p.1 ∩ J).card ≤ d
  off i p hp := T.off i p (mem_filter.mp hp).1

variable [Fintype V]

theorem evaluate : eval univ T.coeff = T.rule := by
  funext i x
  unfold eval coeff rule
  rw [sum_comm]
  exact sum_congr rfl fun p hp => term_evaluation (T.off i p hp) p.2 x

omit [Fintype V] in
theorem trim_zero {s : Finset V} (hs : s ⊆ J) (l : d < s.card)
    (i : V) (u : Finset V) :
    (T.trim d J).coeff i (s ∪ u) = 0 := by
  apply sum_eq_zero
  intro p hp
  have t := (mem_filter.mp hp).2
  refine if_neg fun h => l.not_ge ?_
  exact (card_le_card (subset_inter (subset_union_left.trans h.2) hs)).trans t

theorem trim_fits (d : ℕ) (J : Finset V) : Fits d J (T.trim d J).rule := by
  rw [← evaluate]
  intro x
  have h : LowDegree d J (face univ J x (T.trim d J).coeff) := by
    intro i _ s hs _ l
    exact sum_eq_zero fun u _ => T.trim_zero hs l i u
  exact ⟨_,h.level,fun i hi =>
    funext fun y => (eval_face (subset_univ J) _ hi x y).symm⟩

end Formula

#print axioms Fits.add
#print axioms Formula.evaluate
#print axioms Formula.trim_fits
end Bounds86
