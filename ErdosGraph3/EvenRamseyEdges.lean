import ErdosGraph3.EvenRamseyCycles
import ErdosGraph3.EvenCircuitCount

/-!
# The colour-class inequality

Every colour class avoids the specified cycle. Summing the
edge bound uses all unordered pairs exactly once.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d] {f : Fin n → Fin n → Fin k}

def Good.subgraph (h : Good d f) (c : Fin k) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ f i j = c
  symm := by
    constructor
    intro x y b
    exact ⟨b.1.symm,(h.symm y x).trans b.2⟩
  loopless := by constructor;intro x a;exact a.1 rfl

lemma Good.free (h : Good d f) (c : Fin k) :
    (cycleGraph (2*d)).Free (h.subgraph c) := by
  intro p
  obtain ⟨g,u,v⟩ := wheel (by have := Nat.pos_of_ne_zero (NeZero.ne d);omega) p
  exact h.avoid u c (fun j => (v j).2)

lemma Good.count (h : Good d f) (c : Fin k) :
    #(({p : Fin n × Fin n | p.1 < p.2} : Finset _).filter (fun p => f p.1 p.2 = c)) ≤
      ex n d := by
  have i := card_edgeFinset_le_extremalNumber (h.free c)
  rw [Fintype.card_fin] at i
  refine le_trans ?_ i
  apply card_le_card_of_injOn (fun p => s(p.1,p.2))
  · intro p b
    obtain ⟨j,y⟩ := mem_filter.mp b
    have z : p.1 < p.2 := (mem_filter.mp j).2
    exact mem_edgeFinset.mpr (show (h.subgraph c).Adj p.1 p.2 from ⟨z.ne,y⟩)
  rintro ⟨a,b⟩ m ⟨i,j⟩ w e
  simp at m w e
  grind

theorem Admits.edges (h : Admits d n k) : n.choose 2 ≤ k * ex n d := by
  obtain ⟨f,h⟩ := h
  let E : Finset (Fin n × Fin n) := {p | p.1 < p.2}
  let g := fun i : Fin n × Fin n => f i.1 i.2
  have b := card_eq_sum_card_fiberwise
    (show Set.MapsTo g E (univ : Finset (Fin k)) from fun _ _ => mem_univ _)
  have a : #E = n.choose 2 := by unfold E;rw [Fintype.card_product_filter_lt,Fintype.card_fin]
  rw [← a,b]
  calc
    _ ≤ ∑ _i : Fin k, ex n d := sum_le_sum (fun c _ => h.count c)
    _ = _ := by simp

#print axioms Good.free
#print axioms Good.count
#print axioms Admits.edges
end Bounds555
