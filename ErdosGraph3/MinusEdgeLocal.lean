import ErdosGraph3.MinusEdgePattern

/-!
# When a square has two diagonals of codegree at least three

Each diagonal has precisely three common neighbors.
The third point must be the same on the two sides.
In particular an extra edge appears on each side.
-/

noncomputable section
namespace Bounds766.Missing
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {a b c x y z : V}

variable [Fintype V] {p q : V × V} {S : Finset V}

def row (G : SimpleGraph V) (p : V × V) := joint G p.1 p.2

def code (G : SimpleGraph V) (p : V × V) := #(row G p)

def across (G : SimpleGraph V) (p : V × V) := (row G p).offDiag

lemma in_row : x ∈ row G p ↔ G.Adj p.1 x ∧ G.Adj p.2 x := mem_joint

lemma across_flip (ab : p.1 ≠ p.2) (t : q ∈ across G p) : p ∈ across G q := by
  obtain ⟨x,y,_⟩ := mem_offDiag.mp t
  obtain ⟨ax,bx⟩ := in_row.mp x
  obtain ⟨ay,by'⟩ := in_row.mp y
  exact mem_offDiag.mpr ⟨in_row.mpr ⟨ax.symm,ay.symm⟩,
    in_row.mpr ⟨bx.symm,by'.symm⟩,ab⟩

omit [Fintype V] in
lemma spare (t : 3 ≤ #S) (x y : V) : ∃ z ∈ S, x ≠ z ∧ y ≠ z := by
  by_contra! g
  have s : S ⊆ {x,y} := by
    intro z h
    simp only [mem_insert,mem_singleton]
    grind
  have v := (card_le_card s).trans (card_insert_le x {y})
  rw [card_singleton] at v
  omega

lemma forced (h : Avoid G) (ab : p.1 ≠ p.2) (t : q ∈ across G p)
    (high : 3 ≤ code G q) (hz : z ∈ row G p) (xz : q.1 ≠ z) (yz : q.2 ≠ z) :
    G.Adj q.1 z ∧ row G p ⊆ {q.1,q.2,z} := by
  obtain ⟨c,hc,ac,bc⟩ := spare high p.1 p.2
  obtain ⟨i,j,xy⟩ := mem_offDiag.mp t
  obtain ⟨ax,bx⟩ := in_row.mp i
  obtain ⟨ay,by'⟩ := in_row.mp j
  obtain ⟨xc,yc⟩ := in_row.mp hc
  have eq (w : V) (hw : w ∈ row G p) (xw : q.1 ≠ w) (yw : q.2 ≠ w) : c = w :=
    h ab ac bc xy xw yw ax ay (in_row.mp hw).1 bx by' (in_row.mp hw).2 xc.symm yc.symm
  have cz := eq z hz xz yz
  refine ⟨cz ▸ xc,?_⟩
  intro w hw
  simp only [mem_insert,mem_singleton]
  by_cases a : q.1 = w
  · exact Or.inl a.symm
  by_cases b : q.2 = w
  · exact Or.inr (Or.inl b.symm)
  exact Or.inr (Or.inr ((eq w hw a b).symm.trans cz))

lemma opposite_le (h : Avoid G) (ab : p.1 ≠ p.2) (t : q ∈ across G p)
    (high : 3 ≤ code G p) : code G q ≤ 3 := by
  by_contra! l
  have ne := (mem_offDiag.mp t).2.2
  obtain ⟨z,hz,az,bz⟩ := spare (show 3 ≤ #(row G q) from l.le) p.1 p.2
  have sub := (forced h ne (across_flip ab t) high hz az bz).2
  have m := (card_le_card sub).trans (card_insert_le p.1 {p.2,z})
  have k := card_insert_le p.2 {z}
  rw [card_singleton] at k
  unfold code at l
  omega

#print axioms across_flip
#print axioms forced
#print axioms opposite_le
end Bounds766.Missing
