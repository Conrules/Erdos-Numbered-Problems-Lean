import ErdosGraph3.RamseyObstructionArms

/-!
# Impossibility of two unit increments for fixed shape rules

At gap one the two arms of lengths 1 and k−2 leave only one
possible non-caterpillar minor of the required size. At input
uniformity at most four, the two arm orders already cover every
possible witness against the other colour at gap d ≤ k−2.
These are obstructions for a specified model of stepping up.
-/

noncomputable section
namespace Bounds562.Step.Barrier
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

variable {d e h L : ℕ} {F : Shape → Option Bool}
  {c : Finset (Fin n) → Bool}

lemma unit_left (g : 3 ≤ k) (c : Cert (by_shape f) r (k+1) 1 b) :
    f (arms 1 (r-2)) ≠ b := by
  obtain ⟨l,m,h,a,w,_,e,t⟩ :=
    must c (i := 1) (j := k-2) (by omega) le_rfl (by omega)
  rwa [show l = 1 by omega,show m = r-2 by omega] at t

lemma unit_right (g : 3 ≤ k) (c : Cert (by_shape f) r (k+1) 1 b) :
    f (arms (r-2) 1) ≠ b := by
  obtain ⟨l,m,h,_,w,a,e,t⟩ :=
    must c (i := k-2) (j := 1) (by omega) (by omega) le_rfl
  rwa [show m = 1 by omega,show l = r-2 by omega] at t

theorem unit (g : 3 ≤ k) (c : Cert (by_shape f) r (k+1) 1 true)
    (h : Cert (by_shape f) r (k+1) 1 false) : False := by
  cases a : f (arms 1 (r-2))
  · exact unit_left g h a
  exact unit_left g c a

theorem low (x : r ≤ 4) (g : 3 ≤ k) (y : d+2 ≤ k)
    (c : Cert (by_shape f) r (k+1) 1 true)
    (h : Cert (by_shape f) r (k+d) d false) : False := by
  obtain ⟨l,m,a,_,b,_,e,t⟩ :=
    must h (i := d) (j := k-2) (by omega) le_rfl (by omega)
  have z := Bool.eq_true_of_not_eq_false t
  rcases (show (l = 1 ∧ m = r-2) ∨ (l = r-2 ∧ m = 1) by omega) with ⟨i,j⟩|⟨i,j⟩
  · rw [i,j] at z
    exact unit_left g c z
  rw [i,j] at z
  exact unit_right g c z

#print axioms unit
#print axioms low
end Bounds562.Step.Barrier
