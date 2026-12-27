import ErdosGraph3.ParityCoverEdges

/-!
# Two independent sets in a cover lift

The copies form one side. For the other side we use an old
independent set and the tips of any zones whose groups miss
that set. All tips are available if the set consists of plain
vertices.
-/

namespace Bounds1013.Parity.Cover
open Bounds1011 Finset

variable {I V : Type} (L : Cover I V) (P : V → Prop) (T : I → Prop)

def copies : L.Nodes → Prop
  | .inr (.inl _) => True
  | _ => False

def side : L.Nodes → Prop
  | .inl x => P x
  | .inr (.inl _) => False
  | .inr (.inr i) => T i

instance : DecidablePred L.copies := by
  rintro (x|x|i) <;> simp only [copies] <;> infer_instance

instance [DecidablePred P] [DecidablePred T] : DecidablePred (L.side P T) := by
  rintro (x|x|i) <;> simp only [side] <;> infer_instance

theorem independent : ∀ x y, L.copies x → L.copies y → L.lift.G.Adj x y → False := by
  rintro (x|x|i) (y|y|j) <;> simp [copies,lift,graph,link]

theorem disjoint : ∀ x, L.copies x → L.side P T x → False := by
  rintro (x|x|i) <;> simp [copies, side]

theorem together (hp : ∀ x y, P x → P y → L.G.Adj x y → False)
    (ht : ∀ x i, P x → T i → L.plain x = false → L.zone i x → False) :
    ∀ x y, L.side P T x → L.side P T y → L.lift.G.Adj x y → False := by
  rintro (x|x|i) (y|y|j) <;> simp [side,lift,graph,link] <;> grind

variable [Fintype V] [Fintype I]

theorem size_copies : size L.copies + L.marked = Fintype.card V := by
  simpa [size,copies,Fintype.sum_sum_type] using L.split_order

theorem size_side [DecidablePred P] [DecidablePred T] :
    size (L.side P T) = size P + size T := by
  simp [size,side,Fintype.sum_sum_type]

omit [Fintype V] [Fintype I] in
theorem plain_copies (x : L.Nodes) (h : L.copies x) : L.lift.plain x = true := by
  rcases x with x|x|i <;> simp [copies] at h
  rfl

variable {k v e p q : ℕ} [DecidableRel L.G.Adj] [∀ i, DecidablePred (L.zone i)]

theorem seed [DecidablePred P] [DecidablePred T]
    (hf : Tri L.G) (hh : Height L.face (k+1))
    (hp : ∀ x y, P x → P y → L.G.Adj x y → False)
    (ht : ∀ x i, P x → T i → L.plain x = false → L.zone i x → False)
    (hv : v + L.marked = 2*Fintype.card V + Fintype.card I)
    (he : 2*e + 2*L.inc = 3*darts L.G + 2*L.volume)
    (ha : p + L.marked = Fintype.card V) (hb : size P + size T = q) :
    Seed (k+1) v e p q := by
  refine ⟨L.Nodes,inferInstance,L.lift.G,inferInstance,L.copies,L.side P T,
    inferInstance,inferInstance,L.free hf,L.lift.needs (L.height hh),L.independent,
    L.together P T hp ht,L.disjoint P T,?_,?_,?_,(L.size_side P T).trans hb⟩
  · have := L.order
    omega
  · have := L.count
    omega
  · have := L.size_copies
    omega

#print axioms seed
end Bounds1013.Parity.Cover
