import ErdosGraph3.BurrTailSpecial
import ErdosGraph3.BurrTailHandle
import ErdosGraph3.BurrTailDiagonal

/-!
# How a missed extension restricts the host

When the colour has sufficient minimum degree, an
extension of a clique by two neighbours suffices to
place the entire pattern. Otherwise a small closed
neighbourhood allows a reduction in the other colour.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


structure Missing (n : ℕ) (G : SimpleGraph V) (A B : Finset V)
    (C : SimpleGraph W) (S : Finset W) : Prop extends Handle G A B where
  size : #A ≤ n
  absent : ¬Lands G (A ∪ B) C S
  other : Limited Cᶜ S (2*n)

lemma Missing.restrict (h : Missing n G A B C S) (j : T ⊆ S) :
    Missing n G A B C T :=
  ⟨h.toHandle,h.size,fun b => h.absent (b.mono Subset.rfl j),h.other.restrict j⟩

lemma Missing.thin (h : Missing n G A B C S) (p : Plenty C S (#A+#B)) :
    Thin C S #A := by
  obtain ⟨x,a,y,j,t,g⟩ := h.head
  have q : x ∉ A := fun b => disjoint_left.mp h.apart b a
  have f : Disjoint (insert x A) (B.erase x) := by
    rw [disjoint_insert_left]
    exact ⟨notMem_erase _ _,h.apart.mono_right (erase_subset _ _)⟩
  by_contra v
  have b := g.place f p (by rw [card_insert_of_notMem q];have := card_erase_add_one a; omega)
    (special q (head_size j t) v)
  rw [insert_union,←union_insert,insert_erase a] at b
  exact h.absent b

lemma Missing.low (h : Missing n G A B C S) (r : reserve n i ≤ #S)
    (p : ¬Plenty C S (#A+#B)) : ∃ v ∈ S, #(ball C S v) ≤ 2*#A-2 := by
  have a := h.small
  have l := (reserve_room i h.size (by omega : #B < #A)).trans r
  unfold Plenty at p
  push Not at p
  obtain ⟨x,b,q⟩ := p (by omega)
  exact ⟨x,b,by omega⟩

lemma Missing.next (h : Missing n G A B C S) (u : v ∈ S) :
    ∃ L : Finset V, #L = #A-1 ∧ Miss n G L B C (near C S v) :=
  h.toHandle.peel h.absent u h.other h.size

#print axioms Missing.restrict
#print axioms Missing.thin
#print axioms Missing.low
#print axioms Missing.next
end Bounds545.Bridge
