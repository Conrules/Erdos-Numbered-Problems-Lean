import ErdosGraph3.BridgeJoin
import ErdosGraph3.BridgePrune

/-!
# The exceptional part of the target

Split off all core vertices of target degree greater than L. Twice their
number fits inside a sufficiently large common neighbourhood. Every
vertex left in the core then has degree at most L there.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}

variable [Fintype W] {L : ℝ}

def exceptional (H : SimpleGraph W) (A : Finset W) (L : ℝ) :=
  A.filter (fun y => L < (deg H univ y:ℝ))

lemma exceptional_size (H : SimpleGraph W) [DecidableRel H.Adj]
    (lp : 0 < L) (A : Finset W) (bound : 4*(#H.edgeFinset:ℝ) ≤ (#I:ℝ)*L) :
    2*#(exceptional H A L) ≤ #I := by
  let E := exceptional H A L
  have vol : (#E:ℝ)*L ≤ 2*(#H.edgeFinset:ℝ) := by
    calc
      _ = ∑ _x ∈ E, L := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ E, (deg H univ x:ℝ) :=
        sum_le_sum (fun _ hx => (mem_filter.mp hx).2.le)
      _ ≤ _ := by
        exact_mod_cast (subcount (A := E) (deg H univ)).trans_eq (deg_sum H)
  have e : 2*(#E:ℝ) ≤ #I := by
    apply le_of_mul_le_mul_right _ lp
    linarith only [vol,bound]
  exact_mod_cast e

lemma after_exceptional (H : SimpleGraph W) (A : Finset W) (L : ℝ) :
    ∀ y ∈ A \ exceptional H A L, (deg H (A \ exceptional H A L) y:ℝ) ≤ L := by
  intro y hy
  have r := mem_sdiff.mp hy
  refine (Nat.cast_le.mpr (deg_mono H (subset_univ _) y)).trans (le_of_not_gt ?_)
  exact fun h => r.2 (mem_filter.mpr ⟨r.1,h⟩)

lemma small_core (H : SimpleGraph W) [DecidableRel H.Adj] (pos : 0 < N)
    (edges : 36864 * #H.edgeFinset ≤ N) (F : ℕ) : 6144 * #(core H N F) ≤ F := by
  apply le_of_mul_le_mul_right _ pos
  linarith only [core_volume H N F,Nat.mul_le_mul_left F edges]

#print axioms exceptional_size
#print axioms after_exceptional
#print axioms small_core
end Bounds567.Packing
