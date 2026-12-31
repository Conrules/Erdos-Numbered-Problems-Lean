import ErdosGraph3.PlaneTrimMiss
import ErdosGraph3.PlaneRepairCost

/-!
# A finite alteration criterion for blocking

The bound on each probability leads to a sample with at
most n misses after deletion. Add representatives at the
deterministic cost from PlaneRepairCost.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {p t r x y z : ℝ}

variable [Fintype L]

variable [Fintype P]
open Sample

theorem Family.thinning (h : Family A n) (a : 0 ≤ p) (b : p ≤ 1)
    (g : 0 ≤ t) (w : rate n d p t ≤ 1/(n:ℝ)) :
    ∃ S : Finset P, Bounded A S (cap n p) ∧ (missed A S).card ≤ n := by
  obtain ⟨S,e⟩ := aggregate a b (fun S => missed A (trim A (cap n p) S))
    h.count h.pos (fun i => (h.miss_bound a b g i d).trans w)
  exact ⟨_,trim_le S A (by unfold cap; positivity),e⟩

theorem Family.alteration (h : Family A n) (a : 0 ≤ p) (b : p ≤ 1)
    (g : 0 ≤ t) (w : rate n d p t ≤ 1/(n:ℝ)) (v : 0 < r) :
    ∃ S : Finset P, Meets A S (cap n p + (1+(exp r+2*log n)/r)) := by
  obtain ⟨_,y,z⟩ := h.thinning a b g w
  obtain ⟨T,_,j⟩ := h.few y z v
  exact ⟨T,j⟩
#print axioms Family.thinning
#print axioms Family.alteration
end Bounds1159
