import ErdosGraph3.StarMoment

/-!
# A perfect matching inside a cubic defect graph

At order m(m+1)+4 with m even and at least four, a graph
avoiding the two Ramsey alternatives has exactly one unpaired
edge at each vertex. Write t for the resulting mate map.
The other two defect edges at each vertex are called links.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

def Link (G : SimpleGraph V) (x y : V) : Prop :=
  (gap G).Adj x y ∧ ¬ G.Adj x y

@[simp] lemma link_iff : y ∈ rest G x ↔ Link G x y := by
  simp [Link,rest,mem_unpaired]
  tauto

omit [Fintype V] [DecidableRel G.Adj] in
lemma Link.symm (a : Link G x y) : Link G y x :=
  ⟨a.1.symm,fun v => a.2 v.symm⟩

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) extends Near G m 3 where
  t : V → V
  edge : ∀ x, G.Adj x (t x)
  defect : ∀ x, (gap G).Adj x (t x)
  single : ∀ x y, G.Adj x y → (gap G).Adj x y → t x = y

lemma one (g : Near G m 3) (q : Even m) (l : 3 < m) (x : V) :
    #(unpaired G x) = 1 := by
  obtain ⟨y,a,b⟩ := g.lighter l x
  obtain ⟨i,j⟩ := g.parity x
  obtain ⟨u,v⟩ := g.parity y
  obtain ⟨s,w⟩ := q
  have t := g.local_bound a b
  omega

lemma frame (g : Near G m 3) (q : Even m) (l : 3 < m) : Nonempty (Frame G m) := by
  choose t f using fun x => card_eq_one.mp (one g q l x)
  have e (x y : V) : G.Adj x y ∧ (gap G).Adj x y ↔ y = t x := by
    rw [← mem_unpaired,f,mem_singleton]
  exact ⟨g,t,fun x => ((e x _).mpr rfl).1,fun x => ((e x _).mpr rfl).2,
    fun x y a b => ((e x y).mp ⟨a,b⟩).symm⟩

namespace Frame
variable (h : Frame G m)

lemma inv (x : V) : h.t (h.t x) = x :=
  h.single _ _ (h.edge x).symm (h.defect x).symm

include h in
lemma count (x : V) : #(unpaired G x) = 1 := by
  apply card_eq_one.mpr
  exact ⟨h.t x,Finset.ext fun y => by
    rw [mem_singleton,mem_unpaired]
    exact ⟨fun a => (h.single _ _ a.1 a.2).symm,
      fun e => e.symm ▸ (show G.Adj x (h.t x) ∧ (gap G).Adj x (h.t x)
        from ⟨h.edge x,h.defect x⟩)⟩⟩

include h in
lemma links (x : V) : #(rest G x) = 2 := by
  have := h.toNear.rest_size x
  rw [h.count] at this
  omega
end Frame
#print axioms one
#print axioms frame
#print axioms Frame.inv
#print axioms Frame.links
end Bounds552.Cubic
