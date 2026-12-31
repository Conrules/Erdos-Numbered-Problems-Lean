import ErdosGraph3.ShadowCross
import ErdosGraph3.RainbowSquareCells

/-!
# A signed count over two edges of a link

Between two matched pairs we count at most one ordered
incidence in the specified direction. If the pairs agree,
the two possible coincidences cost one extra incidence.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)}
  {e f g j S : Finset V} {x y z u v w i a b c d : V} {n : ℕ}

lemma Pairs.cap (t : Pairs H i x y u v) (h : BES H) (k : Linear H) :
    unitAt (graph H).Adj x u + unitAt (graph H).Adj x v +
    unitAt (graph H).Adj y u + unitAt (graph H).Adj y v ≤ 1 := by
  by_cases a : (graph H).Adj x u
  · have b := t.block h k a (Or.inl rfl)
    have c := t.rev.block h k a.symm (Or.inl rfl)
    have d := t.block h k a (Or.inr rfl)
    have r : ¬ (graph H).Adj y u := fun q => c q.symm
    simp [unitAt,a,b,r,d]
  by_cases b : (graph H).Adj x v
  · have c := t.flip.block h k b (Or.inr rfl)
    have d : ¬ (graph H).Adj y v := fun q => t.flip.rev.block h k b.symm (Or.inl rfl) q.symm
    simp [unitAt,a,b,c,d]
  by_cases c : (graph H).Adj y u
  · have d := t.rev.flip.rev.block h k c (Or.inl rfl)
    simp [unitAt,a,b,c,d]
  simp only [unitAt,a,b,c,ite_false,zero_add]
  split <;> norm_num

lemma slot (h : BES H) (k : Linear H) (a : (graph H).Adj i x)
    (b : (graph H).Adj i u) :
    unitAt (graph H).Adj x u + unitAt (graph H).Adj x (mate H i u) +
    unitAt (graph H).Adj (mate H i x) u +
    unitAt (graph H).Adj (mate H i x) (mate H i u) ≤
    1 + (if x = u then 1 else 0) + if x = mate H i u then 1 else 0 := by
  by_cases t : x = u
  · subst x
    have p := (covered b).swap.turn.edge
    simp [unitAt,p,p.symm,p.ne]
  by_cases s : x = mate H i u
  · subst x
    have p := (covered b).swap.turn.edge
    rw [mate_mate k b]
    simp [unitAt,p,p.symm,p.ne.symm]
  rw [if_neg t,if_neg s,add_zero,add_zero]
  exact (pairs k (covered a) (covered b) t s).cap h k

#print axioms Pairs.cap
#print axioms slot
end Bounds1178
