import ErdosGraph3.TriangleInterfaceSaturated

/-!
# A nonedge leaves only a matching

If two doubled labels are not adjacent, removing that pair
from the doubled labels leaves maximum degree at most one.
An unused point forces this on the full set.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

def Matching (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ D → y ∈ D → z ∈ D → G.Adj x y → G.Adj x z → y = z

def Paired (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ D → y ∈ D → Gᶜ.Adj x y → Matching G (D \ {x,y})

variable (h : Rule G X H Y F)
include h

theorem Rule.matching (t : Hidden G X F B w) (i : w ∈ Y) :
    Matching G (doubles F X \ B) := by
  intro b a c q p l e f
  obtain ⟨j,n⟩ := mem_sdiff.mp q
  obtain ⟨g,m⟩ := mem_sdiff.mp p
  obtain ⟨r,o⟩ := mem_sdiff.mp l
  obtain ⟨v,k,s⟩ := h.opposite g j e.symm t i m n
  by_contra d
  obtain ⟨u,a₁,z,c₁,y⟩ := h.cross g r d
  exact apart h.fresh (h.cell_sub (original j) k) (h.cell_sub (original g) a₁)
    (h.cell_sub (original r) c₁) (h.saturated g j e.symm t i m n k s a₁)
    (h.saturated r j f.symm t i o n k s c₁) y

theorem Rule.paired (a : D ⊆ doubles F X) : Paired G D := by
  intro x y p q s
  obtain ⟨w,i,t⟩ := h.hidden_pair (a p) (a q) s.1 s.2
  have b : D \ {x,y} ⊆ doubles F X \ {x,y} := sdiff_subset_sdiff a Subset.rfl
  exact fun _ _ _ u v l => h.matching t i (b u) (b v) (b l)

lemma Rule.unused (p : w ∈ free F X Y) : Matching G (doubles F X) := by
  simpa using h.matching (h.of_free p) (mem_sdiff.mp p).1

#print axioms Rule.matching
#print axioms Rule.paired
#print axioms Rule.unused
end Bounds544.Interface
