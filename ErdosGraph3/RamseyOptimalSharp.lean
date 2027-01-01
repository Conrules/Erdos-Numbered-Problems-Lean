import ErdosGraph3.RamseyOptimalCertify
import ErdosGraph3.RamseyOptimalRows

/-!
# The exact common floor for large uniformities

In the notation of arXiv:2612.00040, Section 9, Question 4,
the least common threshold for the (+1,+2) step is r+1 for
every input uniformity r at least thirteen, and for seven
and eleven. The lower obstruction is the empty input on r-1
vertices. The upper result allows unequal input targets.
The growth question in Erdős 562 is left open.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

variable {M : Masks}

variable {w₀ : Tag} {D : ℕ}

def Range (r : ℕ) := r = 7 ∨ r = 11 ∨ 13 ≤ r

theorem tested : Verified := fun _ h => rows h

theorem transfer (a : Range r) (x : r+1 ≤ k) (y : r+1 ≤ m)
    (g : Off (Fin n) r k m) : Off (Word n) (r+1) (k+1) (m+2) := by
  by_cases u : r = 7
  · subst r
    exact transfer7 x y g
  unfold Range at a
  have e : Eligible (r+1) := by unfold Eligible; omega
  have t := tested.certify e (h := 1) (z := true) (by decide) (by decide) (by decide)
  have f := tested.certify e (h := 2) (z := false) (by decide) (by decide) (by decide)
  obtain ⟨d,l,w⟩ := g
  exact ⟨_,t.step (free _) (by omega) (by omega) l,
    f.step (free _) (by omega) (by omega) w⟩

theorem sharp (a : Range r) : Threshold r m ↔ r+1 ≤ m := by
  refine ⟨necessary (by unfold Range at a; omega),?_⟩
  intro h k x n
  exact transfer a (h.trans x) (h.trans x)

theorem bound (a : Range r) (x : r+1 ≤ k) (y : r+1 ≤ m) :
    2^(Ramsey r k m - 1) < Ramsey (r+1) (k+1) (m+2) :=
  threshold.mp (transfer a x y (predecessor (by omega) (by omega) r)).power

theorem diagonal_bound (a : Range r) (x : r+1 ≤ k) :
    2^(R r k - 1) < R (r+1) (k+2) := by
  have g := predecessor (by omega : 0 < k) (by omega : 0 < k) r
  have v := (transfer a x x g).weaken (by omega : k+1 ≤ k+2) le_rfl
  rw [diagonal] at v
  exact off_diag.mp v.power

#print axioms tested
#print axioms transfer
#print axioms sharp
#print axioms bound
#print axioms diagonal_bound
end Bounds562.Step.Optimal
