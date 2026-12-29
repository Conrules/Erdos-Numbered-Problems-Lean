import ErdosGraph3.CubeWeightsChange

/-!
# Integral fields on the new dimensions

Write r = t·2ᵏ. For every admissible a, the dimensions
r²+1+2ta and r²+1−2ta have a signing with fields r−1
and r+1 only. The central case a = 0 is included.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Weights

variable {w v z : List ℕ} {a b c d r n k t : ℕ} {P : ℤ → Prop}

def Around (r d n : ℕ) := n = r^2+1+2*d ∨ n+2*d = r^2+1

theorem witness (e : Around r d n) :
    ∃ b, NextTo d b ∧ n+d^2 = r^2+b^2 := by
  by_cases h : d = 0
  · subst d
    exact ⟨1,Or.inl rfl,by unfold Around at e; omega⟩
  rcases e with e|e
  · exact ⟨d+1,Or.inl rfl,by rw [e]; ring⟩
  refine ⟨d-1,Or.inr (by omega),?_⟩
  have u : d-1+1 = d := by omega
  generalize d-1 = b at u ⊢
  rw [← u] at e ⊢
  nlinarith only [e]

theorem construct (pt : 0 < t) (g : Expose [2^k] a)
    (e : Around (t*2^k) (t*a) n) : Field (List.replicate n 1) (Band (t*2^k)) := by
  obtain ⟨v,s,j,l⟩ := g
  obtain ⟨b,h,q⟩ := witness e
  have f := (s.lifts.field (single (2^k))).mul t
  rw [List.map_cons] at f
  have w := change_field f h
  have z := (positive_cons.mp (s.positive (by simp))).2
  have y := release (positive_mul pt z) (h.primitive l) w
  have m := s.norm
  simp only [energy_cons,energy_nil,add_zero] at m
  have d : energy (b::v.map (t*·)) = n := by
    rw [energy_cons,energy_mul]
    nlinarith only [q,congrArg (fun u => t^2*u) m]
  rw [d] at y
  exact y

theorem center (r : ℕ) : Field (List.replicate (r^2+1) 1) (Band r) := by
  have f := (dummy r).field (single r)
  have s := (swap 0 r []).lifts.field f
  have t := change_field s (show NextTo 0 1 by left; rfl)
  have j := (swap r 1 []).lifts.field t
  have u : Primitive [r,1] := fun d _ h => Nat.eq_one_of_dvd_one (h 1 (by simp))
  simpa using release (w := [1]) (by simp) u j

theorem family (pt : 0 < t) (h : 15*a ≤ 7*2^k ∨ 2*a = 2^k)
    (e : Around (t*2^k) (t*a) n) : Field (List.replicate n 1) (Band (t*2^k)) := by
  by_cases u : 0 < a
  · exact construct pt (prescribe u h) e
  have z : n = (t*2^k)^2+1 := by
    have j : a = 0 := by omega
    simpa [Around,j] using e
  rw [z]
  exact center _

end Weights

#print axioms Weights.witness
#print axioms Weights.construct
#print axioms Weights.center
#print axioms Weights.family
end Bounds86
