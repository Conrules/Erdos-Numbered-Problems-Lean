import ErdosGraph3.EvenRamseySquare
import ErdosGraph3.BipartiteUpper

/-!
# Finite bounds for the four-cycle

Translate the balanced biclique bound for #558 to the cycle
formulation here. The lower construction works over all finite
fields, and the upper bound holds for every k at least three.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

theorem via_biclique [NeZero d] (u : 2 ≤ d) (h : Bounds558.Forces k d d n) :
    ramsey d k ≤ n := by
  apply (least u k).2
  intro f s
  let C : TopEdgeLabeling (Fin n) (Fin k) :=
    EdgeLabeling.mk (fun x y _ => f x y) (fun x y _ => s y x)
  obtain ⟨c,b⟩ := h C
  have z := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨v,i,g⟩ := wheel (by omega : 2 ≤ 2*d) ((from_wheel divide_inj Hamilton).trans b)
  refine ⟨v,i,c,?_⟩
  intro j
  obtain ⟨_,e⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp (g j)
  exact e

theorem square_upper (u : 3 ≤ k) : ramsey 2 k ≤ k^2+k :=
  via_biclique le_rfl (Bounds558.c4_upper u)

theorem square_lower (h : IsPrimePow q) : q^2+2 ≤ ramsey 2 q := by
  obtain ⟨F,_,_,s⟩ := field_of_size h
  have b : Admits 2 (q^2+1) q := by
    refine (Square.avoids (F := F)).bound ?_ s.le
    simp [s,pow_two]
  exact b.lt le_rfl

theorem interval (u : 3 ≤ q) (h : IsPrimePow q) :
    q^2+2 ≤ ramsey 2 q ∧ ramsey 2 q ≤ q^2+q :=
  ⟨square_lower h,square_upper u⟩

#print axioms via_biclique
#print axioms square_upper
#print axioms square_lower
#print axioms interval
end Bounds555
