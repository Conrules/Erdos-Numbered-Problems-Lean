import ErdosGraph3.SquaresSum

/-!
# K₃,₃ with one edge removed

Non-induced copies are forbidden. If a square has an
additional common neighbor on each diagonal, then those
two extra vertices must coincide. This possibility matters
for graphs that are not bipartite.
-/

noncomputable section
namespace Bounds766.Missing
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {a b c x y z : V}

/-- The complete bipartite graph on two triples minus the edge 2--5. -/
def hole : SimpleGraph (Fin 6) :=
  edge 0 3 ⊔ edge 0 4 ⊔ edge 0 5 ⊔ edge 1 3 ⊔ edge 1 4 ⊔ edge 1 5 ⊔ edge 2 3 ⊔ edge 2 4

lemma hole_size : hole.edgeSet.ncard = 8 := by
  let E : Finset (Sym2 (Fin 6)) :=
    {s(0,3),s(0,4),s(0,5),s(1,3),s(1,4),s(1,5),s(2,3),s(2,4)}
  have h : hole.edgeSet = (E : Set (Sym2 (Fin 6))) := by
    simp only [hole,edgeSet_sup]
    repeat rw [edgeSet_edge_of_ne (by decide)]
    ext e
    simp only [Set.mem_union,Set.mem_singleton_iff,mem_coe,E,mem_insert,mem_singleton]
    tauto
  rw [h,Set.ncard_coe_finset]
  decide

def Avoid (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c x y z : V⦄, a ≠ b → a ≠ c → b ≠ c → x ≠ y → x ≠ z → y ≠ z →
    G.Adj a x → G.Adj a y → G.Adj a z → G.Adj b x → G.Adj b y → G.Adj b z →
    G.Adj c x → G.Adj c y → c = z

theorem avoid (h : hole.Free G) : Avoid G := by
  intro a b c x y z ab ac bc xy xz yz ax ay az bx by' bz cx cy
  by_contra cz
  apply h
  let f : Fin 6 → V := ![a,b,c,x,y,z]
  have inj : Function.Injective f := by
    have u := ax.ne
    have v := ay.ne
    have w := az.ne
    have i := bx.ne
    have j := by'.ne
    have k := bz.ne
    have p := cx.ne
    have q := cy.ne
    intro l m
    fin_cases l <;> fin_cases m <;> simp [f] <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨f,inj⟩,?_⟩
  simp only [hole,sup_le_iff,edge_le_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨.inr ax,.inr ay⟩,.inr az⟩,.inr bx⟩,.inr by'⟩,.inr bz⟩,.inr cx⟩,.inr cy⟩

theorem Avoid.free (h : Avoid G) : hole.Free G := by
  intro copy
  obtain ⟨f,t⟩ := isContained_iff_exists_le_comap.mp copy
  simp only [hole,sup_le_iff,edge_le_iff] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨ax,ay⟩,az⟩,bx⟩,by'⟩,bz⟩,cx⟩,cy⟩ := t
  have w : f 2 = f 5 := h (a := f 0) (b := f 1) (x := f 3) (y := f 4)
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (ax.resolve_left (by decide)) (ay.resolve_left (by decide)) (az.resolve_left (by decide))
    (bx.resolve_left (by decide)) (by'.resolve_left (by decide)) (bz.resolve_left (by decide))
    (cx.resolve_left (by decide)) (cy.resolve_left (by decide))
  exact (by decide : (2:Fin 6) ≠ 5) (f.injective w)

#print axioms hole_size
#print axioms avoid
#print axioms Avoid.free
end Bounds766.Missing
